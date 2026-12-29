import HawkingRadiation.PackFinish
import HawkingRadiation.FiniteLayerResults
import HawkingRadiation.Bands.Hot
import HawkingRadiation.Bands.HotRN

/-! # The near-horizon example at nine tenths -/

open Set
noncomputable section
namespace HawkingRadiation.Verified
open FiniteLayer Pack
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

theorem hot_band :
    hotBand ∈ Ioo (-12614:ℝ) (-12586) := by
  have he := Sample.finish .hot Bands.hot Bands.hotRN (-12614) (-12586) (by decide +kernel)
  push_cast at he
  exact he

theorem near_horizon :
    Layer.Smooth inside ∧ inside.asymptotic ∧ inside.τ = 9/10 ∧
    1000000000*(sphericalPower inside-Charged.power (9/10)) ∈ Ioo (-1262:ℝ) (-1258) ∧
    classPower Exterior.asymptotic sphericalPower (9/10) < Charged.power (9/10) :=
  FiniteLayer.near_horizon hot_band

end HawkingRadiation.Verified
