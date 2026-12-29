import HawkingRadiation.Bands.Hot01
import HawkingRadiation.Bands.Hot02
import HawkingRadiation.Bands.Hot03
import HawkingRadiation.Bands.Hot04
import HawkingRadiation.Bands.Hot05
import HawkingRadiation.Bands.Hot06
import HawkingRadiation.Bands.Hot07

/-! # Complete sum for the hot layer -/

namespace HawkingRadiation.Pack.Bands

def hot : Full (.power .hot false) :=
  (((((hot01.append hot02).append hot03).append hot04).append hot05).append hot06).append hot07

end HawkingRadiation.Pack.Bands
