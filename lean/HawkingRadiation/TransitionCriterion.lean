import HawkingRadiation.TransitionCriterionError

/-! # Local variational tests for the physical spherical power

Tests on the two nonnegative control directions suffice at first
order. A negative value, including at a boundary of the annulus,
is realized by smooth finite-mass exteriors of arbitrarily small
positive size. Vanishing values require separate consideration.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response.VariationLaw

variable {a b τ : ℝ} {U V : ℝ → ℝ}

theorem descent (law : VariationLaw τ a b U V)
    (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hn : ∃ s ∈ Icc a b, U s < 0 ∨ V s < 0) :
    ∀ η : ℝ, 0 < η → ∃ e : Exterior,
      Layer.Smooth e ∧ e.finiteMass ∧ Localized e a b ∧ e.τ = τ ∧
      0 < size e a b ∧ size e a b < η ∧ sphericalPower e < Charged.power τ := by
  obtain ⟨_,_,hc,hd,hp,hs,hX,hY⟩ := negative_direction hab hU hV hn
  exact law.direction_descent ha hab hτ hU hV hc hd hp hs hX hY

theorem necessary (law : VariationLaw τ a b U V)
    (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hm : LocalMinimum τ a b) :
    ∀ s ∈ Icc a b, 0 ≤ U s ∧ 0 ≤ V s := by
  obtain ⟨η,hη,hh⟩ := hm
  intro s hs
  by_contra hn
  have hw : U s < 0 ∨ V s < 0 := by
    rcases lt_or_ge (U s) 0 with hu|hu
    · exact Or.inl hu
    exact Or.inr (lt_of_not_ge (fun hv => hn ⟨hu,hv⟩))
  obtain ⟨e,he,hf,hl,ht,_,hx,hp⟩ := law.descent ha hab hτ hU hV ⟨s,hs,hw⟩ η hη
  exact hp.not_ge (hh e he hf hl ht hx)

end HawkingRadiation.Response.VariationLaw
