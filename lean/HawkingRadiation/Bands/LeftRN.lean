import HawkingRadiation.Bands.LeftRN01
import HawkingRadiation.Bands.LeftRN02
import HawkingRadiation.Bands.LeftRN03
import HawkingRadiation.Bands.LeftRN04
import HawkingRadiation.Bands.LeftRN05
import HawkingRadiation.Bands.LeftRN06

/-! # Complete sum for the left reference -/

namespace HawkingRadiation.Pack.Bands

def leftRN : Full (.power .left true) :=
  ((((leftRN01.append leftRN02).append leftRN03).append leftRN04).append leftRN05).append leftRN06

end HawkingRadiation.Pack.Bands
