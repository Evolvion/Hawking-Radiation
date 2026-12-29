import HawkingRadiation.Bands.HotRN01
import HawkingRadiation.Bands.HotRN02
import HawkingRadiation.Bands.HotRN03
import HawkingRadiation.Bands.HotRN04
import HawkingRadiation.Bands.HotRN05
import HawkingRadiation.Bands.HotRN06
import HawkingRadiation.Bands.HotRN07

/-! # Complete sum for the hot reference -/

namespace HawkingRadiation.Pack.Bands

def hotRN : Full (.power .hot true) :=
  (((((hotRN01.append hotRN02).append hotRN03).append hotRN04).append hotRN05).append hotRN06).append hotRN07

end HawkingRadiation.Pack.Bands
