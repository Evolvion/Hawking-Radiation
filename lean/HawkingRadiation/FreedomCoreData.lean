import HawkingRadiation.HorizonNecessity
import HawkingRadiation.AngularRadial

/-! # Interface for the inner-layer construction

The exterior beyond b is the smooth reference at temperature u, in
units for which its putative horizon radius is R.
-/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

structure Match (e : Exterior) (u R b : ℝ) : Prop where
  smooth : Layer.Smooth e
  temp : (reference u).τ = u
  positive : 0 < u
  radius : R ∈ Icc (9/10:ℝ) (11/10)
  join : b ∈ Ioc (1:ℝ) (11/10)
  before : R < b
  outside : ∀ r, b ≤ r →
    e.f r = (reference u).f (r/R) ∧ e.A r = (reference u).A (r/R) ∧
    e.E r = (reference u).E (r/R) ∧ e.P r = (reference u).P (r/R) ∧
    e.S r = (reference u).S (r/R)
  increase : ∀ r ∈ Ioc (1:ℝ) b, ∃ d, HasDerivAt (Angular.centrifugal e) d r ∧ 0 ≤ d

end HawkingRadiation.Freedom
