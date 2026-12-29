import HawkingRadiation.PackFinish
import HawkingRadiation.FiniteLayerResults
import HawkingRadiation.Bands.Outer
import HawkingRadiation.Bands.OuterRN
import HawkingRadiation.Bands.Left
import HawkingRadiation.Bands.LeftRN
import HawkingRadiation.Bands.Right
import HawkingRadiation.Bands.RightRN

/-! # The outer layer and its fixed-family crossing -/

open Set
noncomputable section
namespace HawkingRadiation.Verified
open FiniteLayer Pack
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

theorem outer_band :
    outerBand 0.002 0.056 ∈ Ioo (-48819:ℝ) (-48741) := by
  have he := Sample.finish .outer Bands.outer Bands.outerRN (-48819) (-48741) (by decide +kernel)
  push_cast at he
  exact he

theorem outer_lower :
    1000000000*(sphericalPower (outerModel 0.002 0.056)-Charged.power 0.056)
      ∈ Ioo (-4882:ℝ) (-4874) ∧
    classPower Exterior.asymptotic sphericalPower 0.056 < Charged.power 0.056 :=
  FiniteLayer.outer_lower outer_band

theorem left_band :
    outerBand 0.0001 0.05675 ∈ Ioo (-159:ℝ) (-81) := by
  have he := Sample.finish .left Bands.left Bands.leftRN (-159) (-81) (by decide +kernel)
  push_cast at he
  exact he

theorem outer_left :
    1000000000*(sphericalPower (outerModel 0.0001 0.05675)-Charged.power 0.05675)
      ∈ Ioo (-16:ℝ) (-8) :=
  FiniteLayer.outer_left left_band

theorem right_band :
    outerBand 0.0001 0.05680 ∈ Ioo (141:ℝ) (219) := by
  rw [show (0.05680 : ℝ) = 0.0568 by norm_num]
  have he := Sample.finish .right Bands.right Bands.rightRN (141) (219) (by decide +kernel)
  push_cast at he
  exact he

theorem outer_right :
    1000000000*(sphericalPower (outerModel 0.0001 0.05680)-Charged.power 0.05680)
      ∈ Ioo (14:ℝ) 22 :=
  FiniteLayer.outer_right right_band

/-- The two sign enclosures belong to the same smooth one-parameter family. -/
theorem crossing :
    ∃ τ ∈ Ioo (0.05675:ℝ) 0.05680, Layer.Smooth (outerModel 0.0001 τ) ∧
      (outerModel 0.0001 τ).asymptotic ∧ (outerModel 0.0001 τ).τ = τ ∧
      sphericalPower (outerModel 0.0001 τ) = Charged.power τ :=
  FiniteLayer.crossing left_band right_band

end HawkingRadiation.Verified
