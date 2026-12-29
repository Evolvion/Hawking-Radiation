import HawkingRadiation.Transfer

/-!
# Free ends, conserved flux and contraction

The free phases need not converge. We use only the limits of the sum of
the two column energies and the oriented area. For a free wave these
are 2 and ±1. The transfer bounds below are consequences of these
boundary conditions, not additional asymptotic assumptions.
-/

open Filter Set Complex
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a b t r : ℝ} {s : Set ℝ}

theorem Solution.reconstruct (P : Solution g k s) (w : Wave g k s)
    (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) (ha : a ∈ s) (hb : b ∈ s)
    (h : P.FundamentalAt a) :
    w.u b = dot (P.field b) (w.u a) (w.v a) ∧
    w.v b = dot (P.velocity b) (w.u a) (w.v a) := by
  let z := P.mix (w.u a) (w.v a)
  have he (r : ℝ) : z.u r = dot (P.field r) (w.u a) (w.v a) ∧
      z.v r = dot (P.velocity r) (w.u a) (w.v a) := by
    simp only [z, mix, Wave.combine, field, velocity, dot, mul_comm]
    exact ⟨trivial, trivial⟩
  have h₀ := he a
  rw [h.left, h.right] at h₀
  simp only [dot, one_re, one_im, I_re, I_im, one_mul, zero_mul, zero_add, add_zero] at h₀
  have hu := w.eq_of_data z hs hpos ha hb h₀.1.symm h₀.2.symm
  exact ⟨hu.1.trans (he b).1, hu.2.trans (he b).2⟩

private theorem lagrange (p q u v : ℝ) :
    (p ^ 2 + q ^ 2) * (u ^ 2 + v ^ 2) = (p * u + q * v) ^ 2 + (p * v - q * u) ^ 2 := by
  ring

/-- Transpose contraction in coordinates. -/
theorem dual_bound {z w : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y, dot z x y ^ 2 + dot w x y ^ 2 ≤ B * (x ^ 2 + y ^ 2)) (p q : ℝ) :
    (p * z.re + q * w.re) ^ 2 + (p * z.im + q * w.im) ^ 2 ≤ B * (p ^ 2 + q ^ 2) := by
  let x := p * z.re + q * w.re
  let y := p * z.im + q * w.im
  have hh := mul_le_mul_of_nonneg_left (h x y) (add_nonneg (sq_nonneg p) (sq_nonneg q))
  rw [lagrange, show p * dot z x y + q * dot w x y = x ^ 2 + y ^ 2
    by unfold x y dot; ring] at hh
  change x ^ 2 + y ^ 2 ≤ _
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with he | hp
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hh, sq_nonneg (p * dot w x y - q * dot z x y)]

theorem Contractive.dual {z w : ℂ} (h : Contractive z w) (p q : ℝ) :
    (p * z.re + q * w.re) ^ 2 + (p * z.im + q * w.im) ^ 2 ≤ p ^ 2 + q ^ 2 := by
  simpa only [one_mul] using dual_bound (z := z) (w := w) (B := 1) zero_le_one
    (by simpa only [one_mul] using! h) p q

theorem Contractive.rows {z w : ℂ} (h : Contractive z w) :
    normSq z ≤ 1 ∧ normSq w ≤ 1 := by
  constructor
  · simpa [normSq_apply, sq] using h.dual 1 0
  · simpa [normSq_apply, sq] using h.dual 0 1

/-- The cross term becomes small at a wall where |z| approaches one. -/
theorem Contractive.cross {z w : ℂ} (h : Contractive z w) :
    |z.re * w.re + z.im * w.im| ≤ √(1 - normSq z) := by
  have e := h z.re z.im
  unfold dot at e
  have he : normSq z ^ 2 + (z.re * w.re + z.im * w.im) ^ 2 ≤ normSq z := by
    rw [normSq_apply]
    simpa only [sq, mul_comm] using e
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith [sq_nonneg (1 - normSq z)]

/-- Intrinsic boundary data for a unit wave with orientation ε. -/
structure FreeEnd (l : Filter ℝ) (z w : ℝ → ℂ) (ε : ℝ) : Prop where
  trace : Tendsto (fun r => normSq (z r) + normSq (w r)) l (𝓝 2)
  area : Tendsto (fun r => wedge (z r) (w r)) l (𝓝 ε)

private theorem free_error (z w : ℂ) (x y : ℝ) :
    (2 * (dot z x y ^ 2 + dot w x y ^ 2) -
      (x ^ 2 + y ^ 2) * (normSq z + normSq w)) ^ 2 ≤
    (x ^ 2 + y ^ 2) ^ 2 * ((normSq z + normSq w) ^ 2 - 4 * (wedge z w) ^ 2) := by
  let p := dot z x y
  let q := dot w x y
  let u := dot z (-y) x
  let v := dot w (-y) x
  have h₁ : (x ^ 2 + y ^ 2) * (normSq z + normSq w) = p ^ 2 + q ^ 2 + (u ^ 2 + v ^ 2) := by
    unfold p q u v dot
    rw [normSq_apply, normSq_apply]
    ring
  have h₂ : (x ^ 2 + y ^ 2) * wedge z w = p * v - q * u := by
    unfold p q u v dot wedge
    ring
  rw [mul_sub, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← mul_pow, ← mul_pow, h₁, h₂]
  change (2 * (p ^ 2 + q ^ 2) - _) ^ 2 ≤ _
  nlinarith only [lagrange p q u v, sq_nonneg (p * u + q * v)]

theorem FreeEnd.direction {l : Filter ℝ} {z w : ℝ → ℂ} {ε : ℝ}
    (h : FreeEnd l z w ε) (hε : ε ^ 2 = 1) (x y : ℝ) :
    Tendsto (fun r => dot (z r) x y ^ 2 + dot (w r) x y ^ 2) l (𝓝 (x ^ 2 + y ^ 2)) := by
  let d (r : ℝ) := 2 * (dot (z r) x y ^ 2 + dot (w r) x y ^ 2) -
    (x ^ 2 + y ^ 2) * (normSq (z r) + normSq (w r))
  have hs := ((h.trace.pow 2).sub ((h.area.pow 2).const_mul 4)).const_mul ((x ^ 2 + y ^ 2) ^ 2)
  norm_num [hε] at hs
  have hd : Tendsto (fun r => d r ^ 2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun r => sq_nonneg (d r)) (fun r => free_error (z r) (w r) x y)
  have h₀ : Tendsto d l (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using! hd.sqrt
  have hl := (h₀.add (h.trace.const_mul (x ^ 2 + y ^ 2))).div_const 2
  rw [zero_add, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hl
  apply hl.congr'
  filter_upwards with r
  unfold d
  ring

/-- The horizon normalization imposes no pointwise limit on the free phase. -/
def Incoming (P : Solution g k (Ioi t)) : Prop :=
  FreeEnd (𝓝[>] t) P.field P.velocity (-1)

theorem Incoming.contracts {P : Solution g k (Ioi t)} (h : Incoming P) (ht : 0 < t)
    (ha : t < a) : Contractive (P.field a) (P.velocity a) := by
  intro x y
  have hd : Tendsto (P.mix x y).energy (𝓝[>] t) (𝓝 (x ^ 2 + y ^ 2)) := by
    apply (FreeEnd.direction h (by norm_num) x y).congr'
    exact Eventually.of_forall fun r => (P.mix_energy x y r).symm
  rw [← P.mix_energy]
  apply ge_of_tendsto hd
  filter_upwards [Ioo_mem_nhdsGT ha] with r hr
  exact (P.mix x y).contraction (convex_Ioi t) (Ioi_subset_Ioi ht.le) hr.1 ha hr.2.le

theorem Incoming.area {P : Solution g k (Ioi t)} (h : Incoming P) (ht : 0 < t)
    (ha : t < a) : wedge (P.field a) (P.velocity a) = -(t / a) ^ 2 := by
  have hlim := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi t)
    (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 t) (𝓝 t))).pow 2 |>.mul (FreeEnd.area h)
  have hc : Tendsto (fun _ => a ^ 2 * wedge (P.field a) (P.velocity a)) (𝓝[>] t)
      (𝓝 (t ^ 2 * -1)) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact P.det_eq (convex_Ioi t) (Ioi_subset_Ioi ht.le) ha hr
  have he := tendsto_nhds_unique tendsto_const_nhds hc
  rw [div_pow, ← neg_div, eq_div_iff (pow_ne_zero 2 (ht.trans ha).ne')]
  linarith

end HawkingRadiation.Transfer
