import HawkingRadiation.TraceLuminosity
import HawkingRadiation.FixedEqualityMeasure
import HawkingRadiation.PrecisionGeometry

/-! # Separation of the cold optimum from saturation of the trace bound

At the optimal cold slope, every fixed-radius speed converges to the
same profile. The integrable envelope gives a universal limit for the
trace deficit. The lapse at radius four gives a strict lower bound.
-/

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform
open Stability

/-- All lapse growth beyond radius four contributes to the trace deficit. -/
theorem deficit_lapse (e : Exterior) :
    3/16 * (1-e.A 4) ≤ geometricDeficit e :=
  le_sub_iff_add_le'.mpr (integrated_speed_lapse e)

/-- The limiting trace deficit at the optimal cold slope. -/
def coldTraceDeficit : ℝ := 1/3 - ∫ r in Ioi 1, Fixed.g r / r^2

variable {e : ℕ → Exterior} (h : Cold e)
  (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
include h he

theorem cold_deficit_limit :
    Tendsto (fun n => geometricDeficit (e n)) atTop (𝓝 coldTraceDeficit) := by
  have hc := (h.fixed_rigidity he).1
  have hi : Tendsto (fun n => ∫ r in Ioi 1, (e n).g r / r^2) atTop
      (𝓝 (∫ r in Ioi 1, Fixed.g r / r^2)) := by
    refine tendsto_integral_of_dominated_convergence (fun r : ℝ => r ^ (-2 : ℝ))
      (fun n => (integrated_speed_integrable (e n)).aestronglyMeasurable)
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
      (fun n => integrated_speed_majorant (e n)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ((hc r r hr le_rfl).2.2.2.1.tendsto_at ⟨le_rfl, le_rfl⟩).div_const _
  have ht : Tendsto (fun n => (e n).τ) atTop (𝓝 0) := h
  unfold coldTraceDeficit geometricDeficit
  rw [show (1 : ℝ)/3 = (2+0)/6 by norm_num]
  exact ((ht.const_add 2).div_const 6).sub hi

theorem cold_deficit_lower :
    3/16 * (1-AStar) ≤ coldTraceDeficit := by
  have h₄ : (1 : ℝ) < 4 := by norm_num
  have hr := (Fixed.radius_mem (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1/4))).1
  have ht := ((h.fixed_rigidity he).1 4 4 h₄ le_rfl).2.1.tendsto_at ⟨le_rfl,le_rfl⟩
  rw [(Fixed.core_fields h₄ hr.le).1] at ht
  exact le_of_tendsto_of_tendsto' ((ht.const_sub 1).const_mul (3/16))
    (cold_deficit_limit h he) (fun n => deficit_lapse (e n))

/-- A sharp cold sequence stays separated from saturation of the geometric trace bound. -/
theorem cold_gap : ∀ᶠ n in atTop, 0.003 < geometricDeficit (e n) := by
  apply (cold_deficit_limit h he).eventually_const_lt
  exact lt_of_lt_of_le (by linarith only [Precision.AStar_interval.2]) (cold_deficit_lower h he)

end HawkingRadiation.Uniform
