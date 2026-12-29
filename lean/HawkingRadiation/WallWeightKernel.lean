import HawkingRadiation.WallWeightIntegral

/-! # Nonnegativity of the modified Planck logarithmic kernel -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

/-- Only the first Euler factor is needed to absorb the oscillatory pair. -/
def logKernel (η s : ℝ) :=
  1/(4*√(π*s))+exp (-(4*π^2*s))+2*exp (-(25*s))*cos (η*s)

variable {s : ℝ}

theorem first_lower (hs : 0 < s) : 1.63 ≤ exp (25*s)/(4*√(π*s)) := by
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← exp_nat_mul,mul_pow,mul_pow,sq_sqrt (by positivity)]
  have he : exp 1*(50*s) ≤ exp (50*s) := by
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (50*s-1)) (exp_pos 1).le
    rw [← exp_add,show 1+(50*s-1)=50*s by ring] at hh
    linarith
  push_cast
  rw [show (2:ℝ)*(25*s)=50*s by ring]
  linarith only [he,mul_lt_mul_of_pos_right pi_lt_d2 hs,
    mul_lt_mul_of_pos_right exp_one_gt_d9 hs,hs]

theorem first_large (hs : 0.06 ≤ s) : 2 ≤ exp (25*s)/(4*√(π*s)) := by
  have hp : 0 < s := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← exp_nat_mul,mul_pow,mul_pow,sq_sqrt (by positivity)]
  have h₃ : 18 ≤ exp 3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 3
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith
  have he : 18*(50*s-2) ≤ exp (50*s) := by
    have hh := mul_le_mul h₃ (add_one_le_exp (50*s-3)) (by linarith) (exp_pos _).le
    rw [← exp_add,show 3+(50*s-3)=50*s by ring] at hh
    linarith
  push_cast
  rw [show (2:ℝ)*(25*s)=50*s by ring]
  linarith only [he,mul_lt_mul_of_pos_right pi_lt_d2 hp,hs]

theorem second_lower (hs : 0 < s) (hu : s ≤ 0.06) :
    0.38 ≤ exp (25*s)*exp (-(4*π^2*s)) := by
  have hπ := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
  have he : -0.9 ≤ 25*s+-(4*π^2*s) := by
    linarith only [mul_le_mul_of_nonneg_right hπ hs.le,hu,hs]
  rw [← exp_add]
  refine le_trans ?_ (exp_le_exp.mpr he)
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp 0.1) (exp_pos (-1)).le
  rw [← exp_add,show (0.1:ℝ)+ -1 = -0.9 by norm_num] at hh
  refine le_trans ?_ hh
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [exp_one_lt_d9]

theorem logKernel_nonneg (η s : ℝ) (hs : 0 < s) : 0 ≤ logKernel η s := by
  apply nonneg_of_mul_nonneg_right _ (exp_pos (25*s))
  rw [logKernel,mul_add,mul_add,mul_one_div,
    show exp (25*s)*(2*exp (-(25*s))*cos (η*s)) = 2*cos (η*s) by
      rw [exp_neg]; field_simp]
  rcases le_total s 0.06 with hu|hu
  · linarith only [first_lower hs,second_lower hs hu,neg_one_le_cos (η*s)]
  linarith only [first_large hu,neg_one_le_cos (η*s),
    mul_pos (exp_pos (25*s)) (exp_pos (-(4*π^2*s)))]

end HawkingRadiation.Uniform.ColdWall
