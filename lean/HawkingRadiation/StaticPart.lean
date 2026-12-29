import HawkingRadiation.ReferenceWaveRegular

/-! # Static part of the regularized wave response -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

def staticPart (g : ℝ → ℝ) (l V c : ℝ) :=
  (∫ y in Ioi l, g y - c/y) - V*l - c*log l

theorem regular_split (f g : ℝ → ℝ) (l V c : ℝ) :
    regular f g l V c = ((∫ x in (0:ℝ)..1, f x - c/x) + ∫ x in Ioi (1:ℝ), f x) +
      staticPart g l V c := by
  unfold regular staticPart
  ring

end HawkingRadiation.ReferenceWave
