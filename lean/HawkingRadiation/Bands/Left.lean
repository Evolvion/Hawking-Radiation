import HawkingRadiation.Bands.Left01
import HawkingRadiation.Bands.Left02
import HawkingRadiation.Bands.Left03
import HawkingRadiation.Bands.Left04
import HawkingRadiation.Bands.Left05
import HawkingRadiation.Bands.Left06

/-! # Complete sum for the left layer -/

namespace HawkingRadiation.Pack.Bands

def left : Full (.power .left false) :=
  ((((left01.append left02).append left03).append left04).append left05).append left06

end HawkingRadiation.Pack.Bands
