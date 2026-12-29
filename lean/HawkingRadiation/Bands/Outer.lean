import HawkingRadiation.Bands.Outer01
import HawkingRadiation.Bands.Outer02
import HawkingRadiation.Bands.Outer03
import HawkingRadiation.Bands.Outer04
import HawkingRadiation.Bands.Outer05
import HawkingRadiation.Bands.Outer06

/-! # Complete sum for the outer layer -/

namespace HawkingRadiation.Pack.Bands

def outer : Full (.power .outer false) :=
  ((((outer01.append outer02).append outer03).append outer04).append outer05).append outer06

end HawkingRadiation.Pack.Bands
