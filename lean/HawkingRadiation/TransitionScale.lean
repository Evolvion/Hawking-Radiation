import HawkingRadiation.TransitionScaleDet
import HawkingRadiation.TransitionCrossRatio

/-! # Continuity of the charged ratios with temperature

The two waves are evaluated at a common radius in horizon units.
The determinants lose their free phases in norm, so no regularity of
the chosen wave phases is required.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {u τ k r : ℝ}

namespace Scale

theorem half_scale (ht : τ ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1) (h : τ/2 ≤ u) :
    baseScale τ / 2 ≤ baseScale u := by
  rw [baseScale_eq ht,baseScale_eq hu,div_right_comm]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem inner_uniform (_hu : u ∈ Ioc (0:ℝ) 1) (hk : 0 < k) (hr : 1 < r) :
    bounded ((baseModes u).inner k) r r ∧
    ‖right ((baseModes u).inner k) r‖ ≤ √(r^2-1) := by
  exact Cross.inner_uniform (Charged.exterior u) hk hr

theorem inner_zero (ht : τ ∈ Ioc (0:ℝ) 1) (hk : 0 < k) (hr : 1 < r) :
    Tendsto (fun u => cross ((baseModes u).inner k) ((baseModes τ).inner k) r)
      (𝓝[Ioc (0:ℝ) 1] τ) (𝓝 0) := by
  exact Cross.inner_zero charged_family ht hk hr

theorem outer_uniform (ht : τ ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1)
    (h : τ/2 ≤ u) (hk : 0 < k) (hr : 1 < r) :
    bounded ((baseModes u).outer k) r (101 + 100/(k*(baseScale τ/2))) := by
  exact Cross.outer_uniform (u := Charged.exterior u) (v := Charged.exterior τ)
    (half_scale ht hu h) hk hr

theorem outer_zero (ht : τ ∈ Ioc (0:ℝ) 1) (hk : 0 < k) (hr : 1 < r) :
    Tendsto (fun u => cross ((baseModes u).outer k) ((baseModes τ).outer k) r)
      (𝓝[Ioc (0:ℝ) 1] τ) (𝓝 0) := by
  exact Cross.outer_zero charged_family ht hk hr

end Scale

/-- The incoming reflection ratio is continuous up to the hot endpoint. -/
theorem q_scale_cont (ht : τ ∈ Ioc (0:ℝ) 1) (hk : 0 < k) (hr : 1 < r) :
    ContinuousWithinAt (fun u => (baseModes u).q k (baseScale u * r)) (Ioc (0:ℝ) 1) τ := by
  exact charged_family.q_cont ht hk hr

/-- The outgoing reflection ratio is continuous up to the hot endpoint. -/
theorem p_scale_cont (ht : τ ∈ Ioc (0:ℝ) 1) (hk : 0 < k) (hr : 1 < r) :
    ContinuousWithinAt (fun u => (baseModes u).p k (baseScale u * r)) (Ioc (0:ℝ) 1) τ := by
  exact charged_family.p_cont ht hk hr

end HawkingRadiation.Response
