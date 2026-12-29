import HawkingRadiation.Geometry

/-! # The admissible auxiliary charge

Write w = r²q. Then the freely propagating trial charge stays
constant, and the geometric cap is the square of r(1−√f).
-/

open Filter Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Exterior

variable (e : Exterior) {r w : ℝ}

def u (r : ℝ) : ℝ := r * (1 - Real.sqrt (e.f r))
def cap (r : ℝ) : ℝ := e.u r ^ 2
def Z (r : ℝ) : ℝ := min (e.cap r) (max 0 (e.W r))
def L (r w : ℝ) : ℝ := e.M r + w / r
def x (r w : ℝ) : ℝ := r / e.L r w
def c (r w : ℝ) : ℝ := w / e.L r w ^ 2

theorem u_bounds (hr : 1 ≤ r) : 0 ≤ e.u r ∧ e.u r ≤ r ∧ e.u r ≤ e.M r := by
  have hr0 : 0 < r := by linarith
  have h₀ := Real.sqrt_nonneg (e.f r)
  have h₁ : Real.sqrt (e.f r) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using (e.f_lt_one hr).le⟩
  have h₂ : e.f r ≤ Real.sqrt (e.f r) := by
    nlinarith [Real.sq_sqrt (e.f_nonneg hr)]
  exact ⟨mul_nonneg hr0.le (sub_nonneg.mpr h₁),
    mul_le_of_le_one_right hr0.le (by linarith),
    mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ 1) hr0.le⟩

theorem cap_identity (hr : 1 ≤ r) :
    r * e.M r = 2 * r * e.u r - e.cap r := by
  unfold cap u M
  linear_combination r ^ 2 * Real.sq_sqrt (e.f_nonneg hr)

theorem Z_nonneg (r : ℝ) : 0 ≤ e.Z r :=
  le_min (sq_nonneg _) (le_max_left _ _)

theorem Z_le_Mg_sq (hr : 1 ≤ r) : e.Z r ≤ e.Mg r ^ 2 := by
  have h := e.u_bounds hr
  exact (min_le_left _ _).trans (pow_le_pow_left₀ h.1 (h.2.2.trans (e.M_le_Mg hr)) 2)

theorem W_of_pos (hw : w ∈ Icc 0 (e.Z r)) (hp : 0 < w) : w ≤ e.W r := by
  have h := hw.2.trans (min_le_right _ _)
  exact (le_max_iff.mp h).resolve_left hp.not_ge

theorem mass_gain (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) :
    0 ≤ 2 * e.E r - w / r ^ 2 := by
  rcases hw.1.eq_or_lt with h | h
  · rw [← h, zero_div, sub_zero]
    exact mul_nonneg (by norm_num) (e.E_nonneg hr.le)
  · have hr0 : 0 < r := by linarith
    have hu := e.W_of_pos hw h
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (by positivity : 0 < r ^ 2), mul_comm]
    exact hu.trans (mul_le_mul_of_nonneg_left (e.Q_le hr.le) (sq_nonneg r))

theorem L_pos (hr : 1 ≤ r) (hw : 0 ≤ w) : 0 < e.L r w :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (e.mass_ge_one hr))
    (div_nonneg hw (by linarith))

theorem L_bounds (hr : 1 ≤ r) (hw : w ∈ Icc 0 (e.Z r)) :
    2 * Real.sqrt w ≤ e.L r w ∧ e.L r w ≤ 2 * r := by
  have hr0 : 0 < r := by linarith
  have h := e.u_bounds hr
  have hw' : w ≤ e.u r ^ 2 := hw.2.trans (min_le_left _ _)
  have hsu := Real.sqrt_le_iff.mpr ⟨h.1, hw'⟩
  have hmul := mul_nonneg (sub_nonneg.mpr hsu)
    (show 0 ≤ 2 * r - e.u r - Real.sqrt w by linarith [h.2.1])
  have hid : r * e.L r w = 2 * r * e.u r - e.u r ^ 2 + w := by
    rw [L, mul_add, mul_div_cancel₀ _ hr0.ne', e.cap_identity hr]
    rfl
  constructor
  · apply le_of_mul_le_mul_left _ hr0
    linarith [Real.sq_sqrt hw.1]
  · apply le_of_mul_le_mul_left _ hr0
    nlinarith [h.2.1]

theorem x_lower (hr : 1 ≤ r) (hw : w ∈ Icc 0 (e.Z r)) : 1 / 2 ≤ e.x r w := by
  apply (le_div_iff₀ (e.L_pos hr hw.1)).mpr
  linarith [(e.L_bounds hr hw).2]

theorem c_mem (hr : 1 ≤ r) (hw : w ∈ Icc 0 (e.Z r)) :
    e.c r w ∈ Icc (0 : ℝ) (1/4) := by
  have hL := e.L_pos hr hw.1
  refine ⟨div_nonneg hw.1 (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hL)).mpr ?_⟩
  have h := pow_le_pow_left₀ (by positivity) (e.L_bounds hr hw).1 2
  nlinarith [Real.sq_sqrt hw.1]

theorem dcap (hr : 1 < r) :
    HasDerivAt e.cap (e.u r * (2 * e.E r - e.cap r / r ^ 2) / Real.sqrt (e.f r)) r := by
  have hr0 : 0 < r := by linarith
  have h := Real.sq_sqrt (e.f_pos hr).le
  have hs := Real.sqrt_pos.mpr (e.f_pos hr)
  have hd := ((hasDerivAt_id' r).fun_mul (((e.df hr).sqrt (e.f_pos hr).ne').const_sub 1)).fun_pow 2
  convert hd using 1
  · rfl
  unfold cap u
  field_simp
  ring_nf
  nlinarith [congrArg (fun z => r * z) h, congrArg (fun z => r * Real.sqrt (e.f r) * z) h]

theorem continuous_Z : ContinuousOn e.Z (Ici 1) := by
  unfold Z W Q cap u
  have h₁ := e.cf
  have h₂ := e.cP
  fun_prop

end HawkingRadiation.Exterior
