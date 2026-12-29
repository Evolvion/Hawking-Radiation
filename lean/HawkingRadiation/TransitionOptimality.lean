import HawkingRadiation.TransitionVariation
import HawkingRadiation.TransitionCriterion

/-! # Tests for local minimality of the Reissner–Nordström spherical power -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

/-- Explicit response of the optical speed to a unit lapse variation
at radius s in the charged background. -/
theorem lapse_jump (hr : 1 < r) (hs : 1 < s) :
    Direction.lapse.jump τ r s =
      if r < s then -(1-1/r)^2
      else (s-1)*(2*(1-2*(1-τ)/s)/r - (4*s-1-5*(1-τ))/r^2) := by
  have hr' := zero_lt_one.trans hr
  have hs' := zero_lt_one.trans hs
  simp only [Direction.jump,hu,Layer.RN]
  split
  · rfl
  field_simp
  ring

variable (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
include ha hab hτ

/-- A negative value, even at an endpoint, rules out a local minimum
in the original smooth finite-mass class. -/
theorem descent (hn : ∃ s ∈ Icc a b, lapsePrice τ s < 0 ∨ stressPrice τ s < 0) :
    ∀ η : ℝ, 0 < η → ∃ e : Exterior,
      Layer.Smooth e ∧ e.finiteMass ∧ Localized e a b ∧ e.τ = τ ∧
      0 < size e a b ∧ size e a b < η ∧ sphericalPower e < Charged.power τ := by
  have ht : τ ∈ Ioc (0:ℝ) 1 := ⟨hτ.1,hτ.2.le⟩
  exact (first_variation ha hab ht).descent ha hab hτ
    (Direction.lapse.price_continuous ha hab ht) (Direction.stress.price_continuous ha hab ht) hn

theorem necessary (hm : LocalMinimum τ a b) :
    ∀ s ∈ Icc a b, 0 ≤ lapsePrice τ s ∧ 0 ≤ stressPrice τ s := by
  have ht : τ ∈ Ioc (0:ℝ) 1 := ⟨hτ.1,hτ.2.le⟩
  exact (first_variation ha hab ht).necessary ha hab hτ
    (Direction.lapse.price_continuous ha hab ht) (Direction.stress.price_continuous ha hab ht) hm

theorem strict_growth (hp : ∀ s ∈ Icc a b, 0 < lapsePrice τ s ∧ 0 < stressPrice τ s) :
    ∃ m : ℝ, 0 < m ∧ ∃ η : ℝ, 0 < η ∧ ∀ e : Exterior, Localized e a b →
      e.τ = τ → size e a b ≤ η → Charged.power τ + m * size e a b ≤ sphericalPower e := by
  have ht : τ ∈ Ioc (0:ℝ) 1 := ⟨hτ.1,hτ.2.le⟩
  exact (first_variation ha hab ht).strict_growth ha hab hτ
    (Direction.lapse.price_continuous ha hab ht) (Direction.stress.price_continuous ha hab ht) hp

theorem sufficient (hp : ∀ s ∈ Icc a b, 0 < lapsePrice τ s ∧ 0 < stressPrice τ s) :
    LocalMinimum τ a b := by
  have ht : τ ∈ Ioc (0:ℝ) 1 := ⟨hτ.1,hτ.2.le⟩
  exact (first_variation ha hab ht).sufficient ha hab hτ
    (Direction.lapse.price_continuous ha hab ht) (Direction.stress.price_continuous ha hab ht) hp

end HawkingRadiation.Response
