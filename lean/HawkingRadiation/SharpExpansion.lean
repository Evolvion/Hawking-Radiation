import HawkingRadiation.ColdExpansion
import HawkingRadiation.HarmonicIdentity

/-! # The common expansion with the closed finite coefficient

The identity below uses the harmonic moment of the inverse radial
coordinate of the limiting optimizer. All limits and integrals are
derived from the physical exterior and the smooth recovery family.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open ReferenceWave

/-- The spherical and full smooth-class infima have the same closed
quadratic coefficient. This also applies to the extended-power definition. -/
theorem sharp_expansion :
    Expansion (leastPower sphericalPower) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) ∧
    Expansion (leastPower Angular.power) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) ∧
    Expansion (fun τ => (extendedInfimum τ).toReal) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) := by
  rw [← finiteStar_eq]
  exact ⟨spherical_expansion,total_expansion,extended_expansion⟩

/-- A common remainder statement for the two infima and the two
physical recovery powers. The logarithm is normalized as log(1/τ). -/
theorem sharp_remainder :
    ∀ P ∈ ({leastPower sphericalPower, leastPower Angular.power,
      sphericalPower ∘ reference, Angular.power ∘ reference} : Set (ℝ → ℝ)),
      Tendsto (fun τ => (P τ - 1 - sigmaStar*τ -
        kappaStar bStar*τ^2*log (1/τ) - gammaStar bStar harmonicMoment*τ^2)/τ^2)
        (𝓝[>] 0) (𝓝 0) := by
  rw [← finiteStar_eq]
  exact cold_expansion

end HawkingRadiation
