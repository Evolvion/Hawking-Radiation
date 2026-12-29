import HawkingRadiation.TransitionBand
import HawkingRadiation.ColdWallTail

/-! # Exponential tail of the upper endpoint test -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer HawkingRadiation.Uniform
variable {k r : ℝ}

def highMajor (k : ℝ) :=
  (550000000 * 42^2 * exp (-2)) * exp ((-20/21)*k)

theorem high_major (hk : 42 < k) : ‖spectral k‖ ≤ highMajor k := by
  have hp : 0 < k := by linarith
  have hu : 6 ≤ √k := le_sqrt_of_sq_le (by linarith)
  have he : budget scale k ≤ 150000/k := by
    refine (budget_mono (by norm_num : (0:ℝ) < 1/13) hp scale_lower.le).trans ?_
    unfold budget
    field_simp
    nlinarith only [hk,mul_le_mul_of_nonneg_left hu hp.le]
  have hw : weight k ≤ k^3*exp (-k)/6 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3100*k)
    refine (ColdWall.high_major (by linarith : 26 ≤ k)).trans ?_
    linarith only [show 0 ≤ k^4*exp (-k) by positivity]
  have h₁ : k ≤ 42*exp ((k-42)/42) := by linarith [add_one_le_exp ((k-42)/42)]
  have h₂ := pow_le_pow_left₀ hp.le h₁ 2
  rw [mul_pow,← exp_nat_mul] at h₂
  refine (spectral_bound hp).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul he hw (weight_pos hp).le (by positivity)) (by norm_num : (0:ℝ) ≤ 22000)).trans ?_)
  calc
    _ = 550000000 * k^2 * exp (-k) := by field_simp; ring
    _ ≤ 550000000 * (42^2 * exp (↑(2:ℕ) * ((k-42)/42))) * exp (-k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (exp_pos _).le
    _ = highMajor k := by
      unfold highMajor
      rw [← mul_assoc, mul_assoc (550000000*42^2),← exp_add,
        mul_assoc (550000000*42^2),← exp_add]
      norm_num
      ring_nf

theorem high_integral : ‖∫ k in Ioi 42, spectral k‖ < 1/1000000 := by
  have hi : IntegrableOn highMajor (Ioi 42) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20:ℝ)/21 < 0) 42).const_mul _
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hi
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using high_major hk)) ?_
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 42
  rw [← exp_nat_mul,Nat.cast_ofNat,mul_one] at he
  unfold highMajor
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-20:ℝ)/21 < 0)]
  have hh : exp (-2)*exp (-20/21*42) = (exp 42)⁻¹ := by rw [← exp_add,← exp_neg]; norm_num
  have h₁ : (exp 42)⁻¹ ≤ ((2.7:ℝ)^42)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  linarith only [hh,h₁]

end HawkingRadiation.Response.Endpoint
