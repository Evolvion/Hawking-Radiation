import HawkingRadiation.QuadraticClosure
import HawkingRadiation.ReferenceWaveExpansion
import HawkingRadiation.AngularFeasible

/-! # The cold expansion through the finite quadratic term

Both infima are taken over the smooth exterior class at each prescribed
positive temperature. The quadratic constant is the absolutely convergent
Planck average of the regularized radial response with the mass shift and
normalization included. No hypothesized scattering remainder is needed.
-/

open Filter Set Real
open scoped Topology ENNReal
noncomputable section

namespace HawkingRadiation
open ReferenceWave

theorem extended_eq_real {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (extendedInfimum τ).toReal = leastPower Angular.power τ := by
  have hp : 0 ≤ leastPower Angular.power τ := by
    refine le_csInf (Angular.feasible _ hτ) ?_
    rintro _ ⟨e,_,_,rfl⟩
    exact Angular.nonnegative e
  rw [extendedInfimum,Angular.power_infimum hτ,ENNReal.toReal_ofReal hp]

theorem spherical_expansion :
    Expansion (leastPower sphericalPower) sigmaStar (kappaStar bStar) finiteStar :=
  reference_spherical_expansion.transfer relative_quadratic.1

theorem total_expansion :
    Expansion (leastPower Angular.power) sigmaStar (kappaStar bStar) finiteStar :=
  reference_spherical_expansion.transfer relative_quadratic.2.1

theorem extended_expansion :
    Expansion (fun τ => (extendedInfimum τ).toReal) sigmaStar (kappaStar bStar) finiteStar :=
  reference_spherical_expansion.transfer relative_quadratic.2.2

theorem reference_total_expansion :
    Expansion (Angular.power ∘ reference) sigmaStar (kappaStar bStar) finiteStar :=
  reference_spherical_expansion.transfer Angular.power_limit

theorem cold_expansion :
    ∀ P ∈ ({leastPower sphericalPower, leastPower Angular.power,
      sphericalPower ∘ reference, Angular.power ∘ reference} : Set (ℝ → ℝ)),
      Tendsto (fun τ => (P τ - 1 - sigmaStar*τ -
        kappaStar bStar*τ^2*log (1/τ) - finiteStar*τ^2)/τ^2) (𝓝[>] 0) (𝓝 0) := by
  intro P hP
  have hh : Expansion P sigmaStar (kappaStar bStar) finiteStar := by
    simp only [mem_insert_iff,mem_singleton_iff] at hP
    rcases hP with rfl|rfl|rfl|rfl
    · exact spherical_expansion
    · exact total_expansion
    · exact reference_spherical_expansion
    · exact reference_total_expansion
  have hl := Tendsto.sub_const hh finiteStar
  rw [sub_self] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have ht : 0 < τ := hτ
  rw [quadraticPart]
  field_simp

end HawkingRadiation
