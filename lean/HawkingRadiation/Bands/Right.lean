import HawkingRadiation.Bands.Right01
import HawkingRadiation.Bands.Right02
import HawkingRadiation.Bands.Right03
import HawkingRadiation.Bands.Right04
import HawkingRadiation.Bands.Right05
import HawkingRadiation.Bands.Right06

/-! # Complete sum for the right layer -/

namespace HawkingRadiation.Pack.Bands

def right : Full (.power .right false) :=
  ((((right01.append right02).append right03).append right04).append right05).append right06

end HawkingRadiation.Pack.Bands
