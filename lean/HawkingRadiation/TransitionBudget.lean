import HawkingRadiation.TransitionJoint
import HawkingRadiation.NegligiblePoint

/-! # Planck domination at fixed positive temperature -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

open Real

theorem weighted_integrable (ht : 0 < t) :
    IntegrableOn (fun k => budget t k*weight k) (Ioi 0) := by
  let C := (5050+50/t)/t^2
  have hp : 0 < C := by unfold C; positivity
  have hm : Measurable (fun k => budget t k*weight k) := by
    unfold budget weight Spectrum.p
    fun_prop
  have hsmall : IntegrableOn (fun k => budget t k*weight k) (Ioc 0 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff
      zero_lt_one).mpr (by norm_num : -1 < (-1/2:ℝ))
    refine Integrable.mono' (hi.const_mul C) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hu := hx.1
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (budget_pos ht hu) (weight_pos hu))]
    refine (mul_le_mul_of_nonneg_left (Negligible.weight_le hu) (budget_pos ht hu).le).trans ?_
    change budget t x * x^2 ≤ C * x^(-1/2:ℝ)
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by norm_num,rpow_neg hu.le,← sqrt_eq_rpow]
    unfold C budget
    field_simp
    linarith [mul_lt_mul_of_pos_right hx.2 ht]
  have hlarge : IntegrableOn (fun k => budget t k*weight k) (Ioi 1) := by
    have hi := weight_integrable.mono_set (Ioi_subset_Ioi zero_le_one)
    refine Integrable.mono' (hi.const_mul C) hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hh : 1 ≤ x := le_of_lt hx
    have hu := zero_lt_one.trans_le hh
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (budget_pos ht hu) (weight_pos hu))]
    apply mul_le_mul_of_nonneg_right _ (weight_pos hu).le
    unfold C budget
    apply div_le_div₀ (by positivity) (add_le_add le_rfl ?_) (by positivity)
    · exact (le_mul_of_one_le_left (sq_nonneg _) hh).trans (le_mul_of_one_le_right
        (by positivity) (one_le_sqrt.mpr hh))
    · exact div_le_div_of_nonneg_left (by norm_num) ht (le_mul_of_one_le_left ht.le hh)
  exact (hsmall.union hlarge).mono_set (fun _ hx => (le_or_gt _ _).imp
    (fun h => ⟨hx,h⟩) (fun h => h))

def thermalBudget (t : ℝ) := ∫ k in Ioi 0, budget t k*weight k

theorem thermalBudget_nonneg (ht : 0 < t) : 0 ≤ thermalBudget t :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hk => mul_nonneg (budget_pos ht hk).le
    (weight_pos hk).le)

end HawkingRadiation.Response
