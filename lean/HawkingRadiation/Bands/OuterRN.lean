import HawkingRadiation.Bands.OuterRN01
import HawkingRadiation.Bands.OuterRN02
import HawkingRadiation.Bands.OuterRN03
import HawkingRadiation.Bands.OuterRN04
import HawkingRadiation.Bands.OuterRN05
import HawkingRadiation.Bands.OuterRN06

/-! # Complete sum for the outer reference -/

namespace HawkingRadiation.Pack.Bands

def outerRN : Full (.power .outer true) :=
  ((((outerRN01.append outerRN02).append outerRN03).append outerRN04).append outerRN05).append outerRN06

end HawkingRadiation.Pack.Bands
