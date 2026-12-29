import HawkingRadiation.ChargedFamily
import HawkingRadiation.TransitionGeometry

/-! # The uniform first variation on a prescribed annulus -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

def firstVariation (e : Exterior) (a b : ℝ) (U V : ℝ → ℝ) :=
  ∫ s in Icc a b, U s * radial e s + V s * tangential e s

/-- Uniform in the shape of the two controls. Their summed integral is the
size of the perturbation. Both the temperature and the annulus are fixed. -/
def VariationLaw (τ a b : ℝ) (U V : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ e : Exterior,
    Localized e a b → e.τ = τ → 0 < size e a b → size e a b ≤ η →
    |sphericalPower e - Charged.power τ - firstVariation e a b U V| ≤ δ * size e a b

end HawkingRadiation.Response
