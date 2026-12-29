import HawkingRadiation.TransitionBand

/-! # The low-frequency part omitted from the endpoint integral -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer HawkingRadiation.Uniform
variable {k r : ℝ}

def cutoff : ℝ := 42*(2/3)^200

theorem cutoff_pos : 0 < cutoff := by unfold cutoff; positivity
theorem cutoff_small : cutoff ≤ 1 := by norm_num [cutoff]

theorem low_major (hk : k ∈ Ioc (0:ℝ) cutoff) :
    ‖spectral k‖ ≤ 22000000000 * k^(-1/2:ℝ) := by
  have hp := hk.1
  have hs := hk.2.trans cutoff_small
  have ht := scale_lower
  refine (spectral_bound hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (budget_mono (by norm_num : (0:ℝ) < 1/13) hp ht.le)
    (weight_pos hp).le) (by norm_num : (0:ℝ) ≤ 22000)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Negligible.weight_le hp)
    (budget_pos (by norm_num : (0:ℝ) < 1/13) hp).le) (by norm_num : (0:ℝ) ≤ 22000)).trans ?_
  rw [show (-1/2:ℝ) = -(1/2) by norm_num,rpow_neg hp.le,← sqrt_eq_rpow]
  unfold budget
  field_simp
  linarith

theorem low_integral : ‖∫ k in Ioc 0 cutoff, spectral k‖ < 1/1000000 := by
  have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff cutoff_pos).mpr
    (by norm_num : -1 < (-1/2:ℝ))
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.const_mul 22000000000)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk using low_major hk)) ?_
  rw [integral_const_mul,← intervalIntegral.integral_of_le cutoff_pos.le,
    integral_rpow (Or.inl (by norm_num))]
  rw [show (-1/2:ℝ)+1 = 1/2 by norm_num,← sqrt_eq_rpow,← sqrt_eq_rpow,sqrt_zero]
  have hs : √cutoff ≤ 2/10^17 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    norm_num [cutoff]
  linarith

end HawkingRadiation.Response.Endpoint
