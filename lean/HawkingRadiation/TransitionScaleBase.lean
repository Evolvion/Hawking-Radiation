import HawkingRadiation.TransitionPower
import HawkingRadiation.ChargedFamily

/-! # Charged modes in thermal and horizon coordinates -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

def baseScale (τ : ℝ) := horizonScale (Charged.exterior τ)
def baseModes (τ : ℝ) : Modes (thermal (Charged.exterior τ) (baseScale τ)) (baseScale τ) :=
  frames (Charged.exterior τ) (horizonScale_pos (Charged.exterior τ))

variable {τ : ℝ}

theorem baseScale_pos (τ : ℝ) : 0 < baseScale τ :=
  horizonScale_pos (Charged.exterior τ)

theorem baseScale_eq (ht : τ ∈ Ioc (0:ℝ) 1) : baseScale τ = τ/(4*π) := by
  rw [baseScale, horizonScale, Charged.temperature ht]

theorem baseScale_cont (ht : τ ∈ Ioc (0:ℝ) 1) :
    ContinuousWithinAt baseScale (Ioc (0:ℝ) 1) τ := by
  exact (continuousWithinAt_id.div_const (4*π)).congr (fun _ hu => baseScale_eq hu)
    (baseScale_eq ht)

theorem baseScale_le_one (ht : τ ∈ Ioc (0:ℝ) 1) : baseScale τ ≤ 1 := by
  rw [baseScale_eq ht, div_le_iff₀ (by positivity)]
  linarith only [ht.2, pi_gt_three]

theorem base_metric (ht : τ ∈ Ioc (0:ℝ) 1) : (Charged.exterior τ).g = Layer.RN τ := by
  funext x
  rw [Charged.exterior_eq ht, Exterior.g]
  exact one_mul _

theorem base_thermal (ht : τ ∈ Ioc (0:ℝ) 1) (r : ℝ) :
    thermal (Charged.exterior τ) (baseScale τ) (baseScale τ * r) = Layer.RN τ r := by
  rw [thermal, base_metric ht, mul_div_cancel_left₀ _ (baseScale_pos τ).ne']

end HawkingRadiation.Response
