import HawkingRadiation.ColdBoxRange01
import HawkingRadiation.ColdBoxRange02
import HawkingRadiation.ColdBoxRange03
import HawkingRadiation.ColdBoxRange04
import HawkingRadiation.ColdBoxRange05
import HawkingRadiation.ColdBoxRange06
import HawkingRadiation.ColdBoxRange07
import HawkingRadiation.ColdBoxRange08
import HawkingRadiation.ColdBoxRange09
import HawkingRadiation.ColdBoxRange10
import HawkingRadiation.ColdBoxRange11
import HawkingRadiation.ColdBoxConclusion

/-! # The uniform lower bound at low temperatures
The eleven wall brackets split into 22 cases, each checked against
the physical comparison data and directed interval tests.
-/

namespace HawkingRadiation.Uniform

open ColdBox

theorem cold_exterior_011 (e : Exterior) (hτ : e.τ ≤ 0.11) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  have h₁ := (range1.join range2).join (range3.join range4)
  have h₂ := (range5.join range6).join (range7.join range8)
  have h₃ := (range9.join range10).join range11
  exact conclude ((h₁.join h₂).join h₃) e hτ

end HawkingRadiation.Uniform
