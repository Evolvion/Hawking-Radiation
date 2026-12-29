import HawkingRadiation.TracePhysical
import HawkingRadiation.ChargedFamily

/-! # Sharp all-temperature logarithmic transmission comparison -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform
open Transfer

/-- Spherical transmission probability at thermal frequency k. -/
def probability₀ (e : Exterior) : ℝ → ℝ :=
  unscale (horizonScale e) (exteriorSpectrum e)

def logarithmicLoss (e : Exterior) :=
  ∫ k in Ioi 0, -log (probability₀ e k)

theorem probability₀_mem (e : Exterior) {k : ℝ} (hk : 0 < k) :
    probability₀ e k ∈ Ioc 0 1 :=
  (exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk

theorem logarithmic_identity {e : Exterior} (he : e.regularOutside) :
    logarithmicLoss e = 2*π^2/e.τ * ∫ r in Ioi 1, e.g r/r^2 := by
  rw [logarithmicLoss,probability₀,Trace.physical he,Trace.density_integral,horizonScale]
  have ht := e.temperature.1
  field_simp
  ring

theorem sharp_log_bound {e : Exterior} (he : e.regularOutside) :
    logarithmicLoss e ≤ π^2*(2+e.τ)/(3*e.τ) := by
  have ht := e.temperature.1
  rw [logarithmic_identity he]
  exact (mul_le_mul_of_nonneg_left (integrated_speed e)
    (by positivity : 0 ≤ 2*π^2/e.τ)).trans_eq (by ring)

theorem sharp_log_eq {e : Exterior} (he : e.regularOutside) :
    logarithmicLoss e = π^2*(2+e.τ)/(3*e.τ) ↔
      ∀ r ≥ 1, e.A r = 1 ∧ e.f r = (1-1/r)*(1-(1-e.τ)/r) := by
  have ht := e.temperature.1
  rw [logarithmic_identity he,← integrated_speed_eq_fields,
    show π^2*(2+e.τ)/(3*e.τ) = (2*π^2/e.τ)*((2+e.τ)/6) by ring]
  exact mul_right_inj' (by positivity : 2*π^2/e.τ ≠ 0)

theorem charged_logarithmic {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) :
    logarithmicLoss (Charged.exterior τ) = π^2*(2+τ)/(3*τ) := by
  have he := Charged.temperature ht
  have hh : logarithmicLoss (Charged.exterior τ) =
      π^2*(2+(Charged.exterior τ).τ)/(3*(Charged.exterior τ).τ) := by
    refine (sharp_log_eq (Charged.smooth ht).outside).mpr ?_
    intro r _
    rw [he,Charged.exterior_eq ht]
    exact ⟨rfl,rfl⟩
  rwa [he] at hh

theorem charged_log_maximal {e : Exterior} (he : e.regularOutside) :
    logarithmicLoss e ≤ logarithmicLoss (Charged.exterior e.τ) ∧
    (logarithmicLoss e = logarithmicLoss (Charged.exterior e.τ) ↔
      ∀ r ≥ 1, e.A r = 1 ∧ e.f r = (1-1/r)*(1-(1-e.τ)/r)) := by
  rw [charged_logarithmic e.temperature]
  exact ⟨sharp_log_bound he,sharp_log_eq he⟩

end HawkingRadiation.Uniform
