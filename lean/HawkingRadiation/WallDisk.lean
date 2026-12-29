import HawkingRadiation.Wall

/-!
# Reduction of order and the wall disk

All estimates here follow from real waves, one normalized outgoing pair,
and the lower speed bound on the finite interval up to the cut. In place
of a comparison with sinc we prove the sufficient uniform bound 5/6 by
integrating the flux equation twice.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a b t r h : ℝ} {w : Wave g k (Ioi t)}

def Reflecting (w : Wave g k (Ioi t)) (a : ℝ) : Prop := w.u a = 1 ∧ w.v a = 0

def kernel (w : Wave g k (Ioi t)) (r : ℝ) : ℝ := 1 / (g r * r ^ 2 * w.u r ^ 2)

def θ (w : Wave g k (Ioi t)) (a b : ℝ) : ℝ := k * a ^ 2 * ∫ r in a..b, kernel w r

namespace Reflecting

theorem field_le_one (hw : Reflecting w a) (hg : Speed g t) (ha : t < a) (hr : a ≤ r) :
    w.u r ^ 2 + w.v r ^ 2 ≤ 1 := by
  have he := w.contraction (convex_Ioi t) (Ioi_subset_Ioi hg.start) ha (ha.trans_le hr) hr
  simpa [Wave.energy, hw.1, hw.2] using he

theorem velocity_lower (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hh : 0 < h) (hf : ∀ r ∈ Icc a b, h ≤ g r) (hr : r ∈ Icc a b) :
    -(k * r) / (3 * h) ≤ w.v r := by
  have hm : MonotoneOn (fun x => x ^ 2 * w.v x + k * x ^ 3 / (3 * h)) (Icc a b) := by
    apply mono_of_deriv (convex_Icc a b)
    intro x hx
    have hu : w.u x ≤ 1 := by nlinarith [hw.field_le_one hg ha hx.1, sq_nonneg (w.v x)]
    have h₁ := hf x hx
    have hd := (w.dflux (ha.trans_le hx.1)).fun_add
      ((((hasDerivAt_id' x).fun_pow 3).const_mul k).div_const (3 * h))
    refine ⟨_, hd, ?_⟩
    have hp := hg.pos (ha.trans_le hx.1)
    have h₂ : h * w.u x ≤ g x := (mul_le_of_le_one_right hh.le hu).trans h₁
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hk.le (sq_nonneg x)) (sub_nonneg.mpr h₂)]
  have he := hm (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  dsimp only at he
  rw [hw.2, mul_zero, zero_add] at he
  have ha₀ := hg.radius_pos ha
  have hr₀ := ha₀.trans_le hr.1
  have he' : 0 ≤ r ^ 2 * w.v r + k * r ^ 3 / (3 * h) := (by positivity : 0 ≤
    k * a ^ 3 / (3 * h)).trans he
  field_simp at he' ⊢
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr₀)
  linarith

theorem field_lower (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hh : 0 < h) (hf : ∀ r ∈ Icc a b, h ≤ g r) (hr : r ∈ Icc a b) :
    1 - (k * r) ^ 2 / (6 * h ^ 2) ≤ w.u r := by
  have hm : MonotoneOn (fun x => w.u x + (k * x) ^ 2 / (6 * h ^ 2)) (Icc a b) := by
    apply mono_of_deriv (convex_Icc a b)
    intro x hx
    have hv := hw.velocity_lower hg hk ha hh hf hx
    have hx₀ := hg.radius_pos (ha.trans_le hx.1)
    have h₁ := hf x hx
    have hp := hg.pos (ha.trans_le hx.1)
    have hd := (w.du (ha.trans_le hx.1)).fun_add
      ((((hasDerivAt_id' x).const_mul k).fun_pow 2).div_const (6 * h ^ 2))
    refine ⟨_, hd, ?_⟩
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp at hv ⊢
    rw [mul_zero, zero_mul, zero_mul]
    apply mul_nonneg hk.le
    nlinarith only [mul_le_mul_of_nonneg_left hv hh.le, mul_le_mul_of_nonneg_left h₁
      (mul_pos hk hx₀).le]
  have he := hm (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  dsimp only at he
  rw [hw.1] at he
  linarith [div_nonneg (sq_nonneg (k * a)) (show (0 : ℝ) ≤ 6 * h ^ 2 by positivity)]

theorem field_floor (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hh : 0 < h) (hf : ∀ r ∈ Icc a b, h ≤ g r)
    (hkb : k * b ≤ h) (hr : r ∈ Icc a b) : 5 / 6 ≤ w.u r := by
  have hr₀ := hg.radius_pos (ha.trans_le hr.1)
  have he : k * r ≤ h := (mul_le_mul_of_nonneg_left hr.2 hk.le).trans hkb
  refine le_trans ?_ (hw.field_lower hg hk ha hh hf hr)
  have h₂ := pow_le_pow_left₀ (mul_pos hk hr₀).le he 2
  field_simp
  linarith

theorem kernel_continuous (hg : Speed g t) (ha : t < a)
    (hp : ∀ x ∈ Icc a b, 0 < w.u x) : ContinuousOn (kernel w) (Icc a b) := by
  intro x hx
  have hx' := ha.trans_le hx.1
  have h₁ := (hg.diff hx').continuousAt
  have h₂ := (w.du hx').continuousAt
  have h₃ := hg.pos hx'
  have h₄ := hg.radius_pos hx'
  have h₅ := hp x hx
  exact (continuousAt_const.div
    ((h₁.mul (continuousAt_id.pow 2)).mul (h₂.pow 2)) (by dsimp; positivity)).continuousWithinAt

/-- Reduction of order for an arbitrary real wave, using conservation
of the radial Wronskian to evaluate its coefficient at the wall. -/
theorem quotient_at_cut (hw : Reflecting w a) (hg : Speed g t) (ha : t < a)
    (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 < w.u x) (z : Wave g k (Ioi t)) :
    z.u b / w.u b - z.u a = θ w a b * z.v a := by
  let c := k * a ^ 2 * z.v a
  let f (r : ℝ) := z.u r / w.u r
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (c * kernel w x) x := by
    have hx' := ha.trans_le hx.1
    have he := w.wronskian_eq z (convex_Ioi t) (Ioi_subset_Ioi hg.start) ha hx'
    rw [Wave.wronskian, Wave.wronskian, hw.1, hw.2, one_mul, zero_mul, sub_zero] at he
    have h₁ := hg.radius_pos hx'
    have h₂ := hg.pos hx'
    have h₃ := hp x hx
    refine ((z.du hx').fun_div (w.du hx') h₃.ne').congr_deriv ?_
    unfold c kernel
    field_simp
    linear_combination -k * he
  have hi := ((continuousOn_const (c := c)).mul (kernel_continuous hg ha hp)
    ).intervalIntegrable_of_Icc hab (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := f) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) hi
  simp only [intervalIntegral.integral_const_mul, f, hw.1, div_one] at he
  rw [← he, θ]
  unfold c
  ring

theorem θ_bounds (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hab : a ≤ b) (hh : 0 < h) (hf : ∀ r ∈ Icc a b, h ≤ g r)
    (hkb : k * b ≤ h) : θ w a b ∈ Icc 0 (2 * k * a / h) := by
  have ha₀ := hg.radius_pos ha
  have hb₀ := ha₀.trans_le hab
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < w.u x :=
    lt_of_lt_of_le (by norm_num) (hw.field_floor hg hk ha hh hf hkb hx)
  let f (x : ℝ) := -((2 / h) / x)
  let f' (x : ℝ) := (2 / h) / x ^ 2
  have hd (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt f (f' x) x := by
    refine (((hasDerivAt_const x (2 / h)).fun_div (hasDerivAt_id' x)
      (ha₀.trans_le hx.1).ne').neg).congr_deriv ?_
    unfold f'
    ring
  have hi : IntervalIntegrable f' volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x hx
    exact (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (ha₀.trans_le hx.1).ne')).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := f) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) hi
  have hl : (∫ x in a..b, kernel w x) ≤ ∫ x in a..b, f' x := by
    apply intervalIntegral.integral_mono_on hab
      ((kernel_continuous hg ha hp).intervalIntegrable_of_Icc hab) hi
    intro x hx
    have hu := hw.field_floor hg hk ha hh hf hkb hx
    have hg₁ := hf x hx
    have hg₀ := hh.trans_le hg₁
    have hx₀ := ha₀.trans_le hx.1
    have hu₀ := hp x hx
    unfold kernel f'
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2 * w.u x ^ 2 by nlinarith) hg₀.le]
  rw [he] at hl
  constructor
  · apply mul_nonneg (mul_pos hk (sq_pos_of_pos ha₀)).le
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have hx₀ := hg.pos (ha.trans_le hx.1)
    unfold kernel
    positivity
  · refine (mul_le_mul_of_nonneg_left hl (mul_pos hk (sq_pos_of_pos ha₀)).le).trans ?_
    unfold f
    field_simp
    nlinarith

end Reflecting

def H (g : ℝ → ℝ) (k b φ : ℝ) : ℝ := exp (tail g b / k) / (k * b * φ) ^ 2

namespace Outgoing

variable {P : Solution g k (Ioi t)}

theorem reduction (ho : Outgoing P) (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 < w.u x) :
    P.M a - (θ w a b : ℂ) =
      ((k * a ^ 2 : ℝ) : ℂ) * P.field b / (P.F a * (w.u b : ℂ)) := by
  have he : P.field b / (w.u b : ℂ) - P.field a = (θ w a b : ℂ) * P.velocity a := by
    apply Complex.ext
    · simpa only [Complex.sub_re, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Solution.field, Solution.velocity] using!
        hw.quotient_at_cut hg ha hab hp P.re
    · simpa only [Complex.sub_im, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Solution.field, Solution.velocity] using!
        hw.quotient_at_cut hg ha hab hp P.im
  have hf := ho.F_ne_zero hg.start hk ha
  have hu := Complex.ofReal_ne_zero.mpr (hp b (right_mem_Icc.mpr hab)).ne'
  rw [Solution.M, Solution.B]
  field_simp
  rw [Solution.F]
  field_simp at he
  linear_combination - ((k * a ^ 2 : ℝ) : ℂ) * he

theorem disk (ho : Outgoing P) (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 < w.u x) :
    Complex.normSq (P.M a - (θ w a b : ℂ)) ≤ (k * a) ^ 2 * H g k b (w.u b) * (P.M a).im := by
  have hf := Complex.normSq_pos.mpr (ho.F_ne_zero hg.start hk ha)
  have ha₀ := hg.radius_pos ha
  have hb₀ := ha₀.trans_le hab
  have hu := hp b (right_mem_Icc.mpr hab)
  have he := ho.field_bound hg hk (ha.trans_le hab)
  rw [ho.reduction hw hg hk ha hab hp, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ho.M_im hg.start ha,
    Solution.N, H]
  field_simp
  linarith

theorem wall_density (ho : Outgoing P) (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hab : a ≤ b) (hp : ∀ x ∈ Icc a b, 0 < w.u x) :
    P.N a ≤ H g k b (w.u b) := by
  have ha₀ := hg.radius_pos ha
  have hp₁ := ho.N_pos hg.start hk ha
  have h₁ := ho.disk hw hg hk ha hab hp
  rw [Complex.normSq_apply, Complex.sub_im, Complex.ofReal_im, sub_zero] at h₁
  have hm := ho.M_im hg.start ha
  have him : 0 < (P.M a).im := by rw [hm]; positivity
  have he : (P.M a).im ≤ (k * a) ^ 2 * H g k b (w.u b) :=
    le_of_mul_le_mul_right ((le_add_of_nonneg_left (mul_self_nonneg _)).trans h₁) him
  rw [hm] at he
  exact le_of_mul_le_mul_left he (by positivity)

/-- Away from the small-frequency endpoint the bound depends only on
the uniform speed floor, even if the geometry beyond b varies. -/
theorem density_at_cut (ho : Outgoing P) (hw : Reflecting w a) (hg : Speed g t)
    (hk : 0 < k) (ha : t < a) (hab : a ≤ b) (hh : 0 < h)
    (hf : ∀ r ∈ Icc a b, h ≤ g r) (hkb : k * b = h) :
    P.N a ≤ exp (3 / h) / (h * (5 / 6)) ^ 2 := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < w.u x :=
    lt_of_lt_of_le (by norm_num) (hw.field_floor hg hk ha hh hf hkb.le hx)
  refine (ho.wall_density hw hg hk ha hab hp).trans ?_
  unfold H
  rw [hkb]
  have he := hg.tail_bound (ha.trans_le hab)
  have hb₀ := hg.radius_pos (ha.trans_le hab)
  have ht : tail g b / k ≤ 3 / h := by
    rw [← hkb, mul_comm, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right he hk.le
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr ht)
    (by positivity)
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (hw.field_floor hg hk ha hh hf hkb.le (right_mem_Icc.mpr hab)) hh.le) 2)

end Outgoing

end HawkingRadiation.Transfer
