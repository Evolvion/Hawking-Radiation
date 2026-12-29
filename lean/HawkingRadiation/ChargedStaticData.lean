import HawkingRadiation.ReferenceWaveAverage
import HawkingRadiation.AngularFeasible

/-! # The extremal charged static field and its renormalized moment -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open ReferenceWave

def velocity0 (k y : ℝ) :=
  (∫ x in (12:ℝ)..y, -(k*x^2)/Layer.RN 0 x)/y^2

def field0 (k y : ℝ) :=
  ∫ x in (12:ℝ)..y, k*velocity0 k x/Layer.RN 0 x

def density0 (k y : ℝ) :=
  (6-24/y+30/y^2-12/y^3)*(-(field0 k y)*2)/y^2 - 2*k^2

def staticMoment :=
  staticPart (density0 1) 12 2 12 - 12^2 +
    Inner.edgePart (Layer.RN 0) 1 +
    staticPart (Inner.density0 1 0 1) 1 4 12 - 2

end HawkingRadiation.Charged
