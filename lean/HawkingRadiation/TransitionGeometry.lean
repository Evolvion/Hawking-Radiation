import HawkingRadiation.LayerProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Annular perturbations at fixed area and temperature

The two nonnegative controls are the derivative of the lapse and the
redshifted tangential stress deficit A V / r. A charged core and an
electrovacuum tail are allowed to change when the controls change.
-/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

def radial (e : Exterior) (s : ℝ) := e.A s * e.U s / s
def tangential (e : Exterior) (s : ℝ) := e.A s * e.V s / s

structure Localized (e : Exterior) (a b : ℝ) : Prop where
  start : 1 < a
  order : a < b
  cr : ContinuousOn (radial e) (Ici 1)
  ct : ContinuousOn (tangential e) (Ici 1)
  support : ∀ s, 1 ≤ s → s ∉ Icc a b → radial e s = 0 ∧ tangential e s = 0

def size (e : Exterior) (a b : ℝ) :=
  ∫ s in Icc a b, radial e s + tangential e s

/-- Unit lapse change at s with the local value F of the metric function f. -/
def hu (r s F : ℝ) :=
  if r < s then -(1-1/r)^2
  else (-(s-1)^2/s - s*F + (1-s^2+5*s^2*F)*(1/s-1/r))/r

def hv (r s : ℝ) := -2*s*max (r-s) 0/r^2

def speedChange (e : Exterior) (f : ℝ → ℝ) (a b r : ℝ) :=
  ∫ s in Icc a b, hu r s (f s) * radial e s + hv r s * tangential e s

theorem radial_nonneg (e : Exterior) {s : ℝ} (hs : 1 < s) : 0 ≤ radial e s :=
  div_nonneg (mul_nonneg (e.A_pos hs.le).le (e.U_nonneg hs)) (zero_lt_one.trans hs).le

theorem tangential_nonneg (e : Exterior) {s : ℝ} (hs : 1 < s) : 0 ≤ tangential e s :=
  div_nonneg (mul_nonneg (e.A_pos hs.le).le (e.V_nonneg hs.le)) (zero_lt_one.trans hs).le

end HawkingRadiation.Response
