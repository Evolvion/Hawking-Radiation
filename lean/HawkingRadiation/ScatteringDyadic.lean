import HawkingRadiation.TransferDyadic
import HawkingRadiation.ScatteringFlat
import HawkingRadiation.Spectrum

/-!
# Dyadic compactness estimate

A finite set of expanded annuli from one residue class has disjoint
interiors. Their losses telescope for both real columns. Summing the
three classes bounds the truncated square sum of optical lengths by
a universal multiple of the Planck integral, without any control on the
size or position of narrow resonances.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {a b k t : ℝ}

/-- Left endpoint of the expanded annulus for the central dyad
[2⁻ʲ, 2·2⁻ʲ]. -/
def start (j : ℕ) : ℝ := 1 / 2 ^ (j + 1)

def Fits (t b : ℝ) (s : Finset ℕ) : Prop :=
  ∀ j ∈ s, t < start j ∧ 8 * start j ≤ b

def Separated (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i + 3 ≤ j

theorem dyad_le {i j : ℕ} (h : i + 3 ≤ j) : 8 * start j ≤ start i := by
  have he : (2 : ℝ) ^ ((i + 1) + 3) ≤ 2 ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at he
  unfold start
  field_simp
  nlinarith

theorem Wave.loss_product (w : Wave g k (Ioi t)) (hg : Speed g t)
    (hu : ∀ r, t < r → w.energy r ≤ 1) (s : Finset ℕ)
    (hs : Fits t b s) (hsep : Separated s) (hb : t < b) :
    w.energy b ≤ exp (-(∑ j ∈ s, loss g (start j) k)) := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simpa using hu b hb
  | insert j s hlt ih =>
    have hn : j ∉ s := fun hj => lt_irrefl _ (hlt j hj)
    have hj := Finset.mem_insert_self j s
    obtain ⟨hl, hr⟩ := hs j hj
    have hsub : s ⊆ insert j s := Finset.subset_insert _ _
    have hfit : Fits t (start j) s := fun i hi =>
      ⟨(hs i (hsub hi)).1, dyad_le (hsep j hj i (hsub hi) (hlt i hi))⟩
    have hsep' : Separated s := fun i hi l hl' => hsep i (hsub hi) l (hsub hl')
    have he := ih hfit hsep' hl
    have ha := w.annulus_loss hg hl
    have hs₀ := hg.radius_pos hl
    have h₁ := w.contraction (convex_Ioi t) (Ioi_subset_Ioi hg.start)
      (show t < 8 * start j by linarith) hb hr
    rw [Finset.sum_insert hn, neg_add, exp_add]
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le))
    have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(loss g (start j) k)))
      (w.energy_nonneg (start j))
    linarith

theorem Outgoing.unit_row {P : Solution g k (Ioi t)} (ho : Outgoing P)
    (hg : Speed g t) (ht : t < 1) (hk : k ∈ Icc (1 : ℝ) 2) :
    Complex.normSq (P.F 1) + Complex.normSq (P.B 1) ≤ 24 * exp 3 := by
  have hk₀ : 0 < k := by linarith [hk.1]
  have hlim : tail g 1 / k ≤ 3 := by
    rw [div_le_iff₀ hk₀]
    linarith [hg.tail_bound ht, hk.1]
  have hE (w : Wave g k (Ioi t)) (hw : w.freeEnergy 1 ≤ exp 3) :
      k ^ 2 * w.energy 1 ≤ 12 * exp 3 := by
    have h₁ := hg.le ht
    have h₂ := hg.pos ht
    have h₃ : (g 1 * w.u 1 / k) ^ 2 ≤ w.u 1 ^ 2 := by
      rw [div_pow, mul_pow, div_le_iff₀ (sq_pos_of_pos hk₀), mul_comm _ (k ^ 2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [hk.1]) (sq_nonneg _)
    have huv : w.v 1 ^ 2 ≤ 2 * w.Z 1 ^ 2 + 2 * w.u 1 ^ 2 := by
      unfold Wave.Z
      nlinarith only [h₃, sq_nonneg (2 * (g 1 * w.u 1 / k) + w.v 1)]
    have hb : w.energy 1 ≤ 3 * exp 3 := by
      unfold Wave.freeEnergy Wave.Y at hw
      unfold Wave.energy
      nlinarith only [hw, huv, sq_nonneg (w.Z 1)]
    have h₄ : k ^ 2 ≤ 4 := by nlinarith [hk.2]
    nlinarith only [mul_le_mul h₄ hb (w.energy_nonneg _) (by norm_num)]
  have he : P.re.freeEnergy 1 ≤ exp 3 := by
    have hr := ho.mix_upper hg hk₀ ht 1 0
    simpa [Solution.mix, Wave.freeEnergy, Wave.Y, Wave.Z, Wave.combine] using
      hr.trans (show exp (tail g 1 / k) * (1 ^ 2 + 0 ^ 2) ≤ exp 3 by
        simpa using exp_le_exp.mpr hlim)
  have hi : P.im.freeEnergy 1 ≤ exp 3 := by
    have hr := ho.mix_upper hg hk₀ ht 0 1
    simpa [Solution.mix, Wave.freeEnergy, Wave.Y, Wave.Z, Wave.combine] using
      hr.trans (show exp (tail g 1 / k) * (0 ^ 2 + 1 ^ 2) ≤ exp 3 by
        simpa using exp_le_exp.mpr hlim)
  rw [Solution.F, Solution.B, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_neg,
    Complex.normSq_ofReal]
  simp only [Complex.normSq_apply, Solution.field, Solution.velocity]
  have hr := hE P.re he
  have hm := hE P.im hi
  unfold Wave.energy at hr hm
  linarith

theorem complex_cauchy (f b z w : ℂ) :
    Complex.normSq (f * z + b * w) ≤
      (Complex.normSq f + Complex.normSq b) * (Complex.normSq z + Complex.normSq w) := by
  have he := Complex.normSq_nonneg (f * (starRingEnd ℂ) w - b * (starRingEnd ℂ) z)
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im] at he ⊢
  linarith

/-- Cost at a fixed frequency, before integrating over the test band. -/
theorem pointwise_cost {P Q : Solution g k (Ioi t)} (ho : Outgoing P)
    (hi : Incoming Q) (hg : Speed g t) (ht : 0 < t) (ht₁ : t < 1) (hk : k ∈ Icc (1 : ℝ) 2)
    (s : Finset ℕ) (hs : Fits t 1 s) (hsep : Separated s) :
    (∑ j ∈ s, loss g (start j) k) ≤ 48 * exp 3 * P.D Q 1 := by
  let L := ∑ j ∈ s, loss g (start j) k
  have h₁ (r : ℝ) (hr : t < r) : Q.re.energy r ≤ 1 := by
    simpa [Wave.energy, dot, Solution.field, Solution.velocity] using hi.contracts ht hr 1 0
  have h₂ (r : ℝ) (hr : t < r) : Q.im.energy r ≤ 1 := by
    simpa [Wave.energy, dot, Solution.field, Solution.velocity] using hi.contracts ht hr 0 1
  have h₃ : Complex.normSq (Q.field 1) + Complex.normSq (Q.velocity 1) ≤ 2 * exp (-L) := by
    have he := Q.re.loss_product hg h₁ s hs hsep ht₁
    have hm := Q.im.loss_product hg h₂ s hs hsep ht₁
    unfold Wave.energy at he hm
    simp only [Complex.normSq_apply, Solution.field, Solution.velocity, L]
    linarith
  have hk₀ : 0 < k := by linarith [hk.1]
  have hp := ho.W_pos hi ht hk₀ ht₁
  have hW : Complex.normSq (P.W Q 1) ≤ 48 * exp 3 / exp L := by
    refine (complex_cauchy _ _ _ _).trans ?_
    have he := mul_le_mul (ho.unit_row hg ht₁ hk) h₃
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by positivity)
    rw [exp_neg] at he
    exact he.trans_eq (by ring)
  rw [P.D_eq Q ht hk₀, ← div_eq_mul_one_div, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right (show L ≤ exp L by linarith [add_one_le_exp L])
    hp.le).trans (by rw [mul_comm]; exact (le_div_iff₀ (exp_pos _)).mp hW)

/-- We only need a representation of the physical spectral factor on
the fixed compact band, so measurability assumptions concern D alone. -/
def OnBand (g : ℝ → ℝ) (t : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ k ∈ Icc (1 : ℝ) 2, ∃ P Q : Solution g k (Ioi t),
    Outgoing P ∧ Incoming Q ∧ D k = P.D Q 1

open HawkingRadiation.Spectrum in
theorem separated_bound {D : ℝ → ℝ} (hD : OnBand g t D) (hg : Speed g t)
    (ht : 0 < t) (ht₁ : t < 1) (hi : IntegrableOn (fun k => D k * p k) (Ioi 0))
    (hn : ∀ k, 0 < k → 0 ≤ D k) (s : Finset ℕ) (hs : Fits t 1 s) (hsep : Separated s) :
    (∑ j ∈ s, min 1 (length g (start j) ^ 2)) ≤
      1260 * (48 * exp 5) * (∫ k in Ioi 0, D k * p k) := by
  let f (j : ℕ) := loss g (start j)
  let w (k : ℝ) := D k * p k
  have hb : (1 : ℝ) ≤ 2 := by norm_num
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
  have hj (j : ℕ) (h : j ∈ s) : IntervalIntegrable (f j) volume 1 2 :=
    (hg.loss_cont (hs j h).1).intervalIntegrable _ _
  have hx : IntervalIntegrable (fun k => ∑ j ∈ s, f j k) volume 1 2 :=
    (continuous_finsetSum s fun j h => hg.loss_cont (hs j h).1).intervalIntegrable _ _
  have hw : IntervalIntegrable w volume 1 2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (hi.mono_set hsub)
  have he (k : ℝ) (hk : k ∈ Icc (1 : ℝ) 2) :
      (∑ j ∈ s, f j k) ≤ 48 * exp 5 * w k := by
    obtain ⟨P, Q, ho, hp, hd⟩ := hD k hk
    have hk₀ := zero_lt_one.trans_le hk.1
    have h₁ : 1 ≤ exp 2 * p k := by
      unfold p
      rw [← mul_div_assoc, le_div_iff₀ (exp_sub_one_pos hk₀)]
      have hk₁ : 1 ≤ k ^ 3 := one_le_pow₀ hk.1
      linarith [exp_le_exp.mpr hk.2, mul_le_mul_of_nonneg_left hk₁ (exp_pos 2).le]
    have h₂ : D k ≤ exp 2 * w k := by
      have hh := mul_le_mul_of_nonneg_left h₁ (hn k hk₀)
      unfold w
      linarith
    have hh := pointwise_cost ho hp hg ht ht₁ hk s hs hsep
    rw [← hd] at hh
    refine hh.trans ?_
    rw [show (5 : ℝ) = 3 + 2 by norm_num, exp_add]
    exact (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 48 * exp 3 by positivity)).trans_eq (by ring)
  have hm := intervalIntegral.integral_mono_on hb hx (hw.const_mul (48 * exp 5)) he
  rw [intervalIntegral.integral_finsetSum hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hb] at hm
  have h₁ := Finset.sum_le_sum (s := s) fun j h => hg.loss_average (hs j h).1
  have h₂ : (∫ k in Ioc 1 2, w k) ≤ ∫ k in Ioi 0, D k * p k := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact mul_nonneg (hn k hk) (p_pos hk).le
    · exact Eventually.of_forall fun _ h => hsub h
  rw [← Finset.sum_div] at h₁
  have he' := h₁.trans (hm.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1260)] at he'
  linarith

open HawkingRadiation.Spectrum in
/-- Uniform dyadic estimate for any finite selection of admissible dyads. -/
theorem dyadic_bound {D : ℝ → ℝ} (hD : OnBand g t D) (hg : Speed g t)
    (ht : 0 < t) (ht₁ : t < 1) (hi : IntegrableOn (fun k => D k * p k) (Ioi 0))
    (hn : ∀ k, 0 < k → 0 ≤ D k) (s : Finset ℕ) (hs : Fits t 1 s) :
    (∑ j ∈ s, min 1 (length g (start j) ^ 2)) ≤
      181440 * exp 5 * (∫ k in Ioi 0, D k * p k) := by
  let f (j : ℕ) := min 1 (length g (start j) ^ 2)
  let C := 1260 * (48 * exp 5) * (∫ k in Ioi 0, D k * p k)
  have hq (u : Finset ℕ) (hu : u ⊆ s) (d : ℕ) (hd : ∀ i ∈ u, i % 3 = d) :
      (∑ i ∈ u, f i) ≤ C := by
    apply separated_bound hD hg ht ht₁ hi hn u (fun i h => hs i (hu h))
    intro i hi j hj hij
    have h₁ := hd i hi
    have h₂ := hd j hj
    omega
  let T := s.filter (fun i => ¬i % 3 = 0)
  have ht' : T ⊆ s := Finset.filter_subset _ _
  have h₀ := hq (s.filter (fun i => i % 3 = 0)) (Finset.filter_subset _ _) 0
    (fun _ h => (Finset.mem_filter.mp h).2)
  have h₁ := hq (T.filter (fun i => i % 3 = 1)) ((Finset.filter_subset _ _).trans ht') 1
    (fun _ h => (Finset.mem_filter.mp h).2)
  have h₂ := hq (T.filter (fun i => ¬i % 3 = 1)) ((Finset.filter_subset _ _).trans ht') 2
    (by
      intro i h
      obtain ⟨h', he⟩ := Finset.mem_filter.mp h
      have hh := (Finset.mem_filter.mp h').2
      omega)
  change (∑ j ∈ s, f j) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i % 3 = 0),
    ← Finset.sum_filter_add_sum_filter_not T (fun i => i % 3 = 1)]
  refine (add_le_add h₀ (add_le_add h₁ h₂)).trans ?_
  unfold C
  linarith

end HawkingRadiation.Transfer
