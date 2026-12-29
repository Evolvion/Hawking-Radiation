import HawkingRadiation.Bands.RightRN01
import HawkingRadiation.Bands.RightRN02
import HawkingRadiation.Bands.RightRN03
import HawkingRadiation.Bands.RightRN04
import HawkingRadiation.Bands.RightRN05
import HawkingRadiation.Bands.RightRN06

/-! # Complete sum for the right reference -/

namespace HawkingRadiation.Pack.Bands

def rightRN : Full (.power .right true) :=
  ((((rightRN01.append rightRN02).append rightRN03).append rightRN04).append rightRN05).append rightRN06

end HawkingRadiation.Pack.Bands
