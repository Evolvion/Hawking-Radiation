import HawkingRadiation.Geometry
import HawkingRadiation.LayerProfile

/-! # A charged core matched through matter to a vacuum exterior -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

/-- Geometric hypotheses uniform in the core lapse, the metric floor and
the matching radius. The charge deficit and exterior mass can vary. -/
structure Profile (e : Exterior) (α β b δ μ : ℝ) : Prop where
  positive : 0 < α
  lower : 0 < β
  radius : 4 ≤ b
  floor : α ≤ e.A 1
  charge : δ ∈ Ioc (0:ℝ) (1/4)
  temperature : e.τ = δ*e.A 1
  core : ∀ r ∈ Icc (1:ℝ) 2, e.f r = Layer.RN δ r ∧ e.A r = e.A 1
  middle : ∀ r ∈ Icc (2:ℝ) b, β ≤ e.A r*e.g r
  tail : ∀ r, b ≤ r → e.f r = 1-μ/r ∧ e.A r = 1

namespace Profile
variable {e : Exterior} {α β b δ μ : ℝ} (h : Profile e α β b δ μ)
include h

theorem radius_pos : 0 < b := by linarith [h.radius]

theorem mass_pos : 0 < μ := by
  have hh := e.f_lt_one (r := b) (by linarith [h.radius])
  rw [(h.tail b le_rfl).1] at hh
  have hm : 0 < μ/b := by linarith
  rw [lt_div_iff₀ h.radius_pos,zero_mul] at hm
  exact hm

theorem mass_lt : μ < b := by
  have hh := e.f_pos (r := b) (by linarith [h.radius])
  rw [(h.tail b le_rfl).1] at hh
  exact (div_lt_one h.radius_pos).mp (by linarith)

end Profile
end HawkingRadiation.Matched
