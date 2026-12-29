import HawkingRadiation.Bands.Endpoint01
import HawkingRadiation.Bands.Endpoint02
import HawkingRadiation.Bands.Endpoint03
import HawkingRadiation.Bands.Endpoint04
import HawkingRadiation.Bands.Endpoint05
import HawkingRadiation.Bands.Endpoint06

/-! # Complete sum for the signed endpoint response -/

namespace HawkingRadiation.Pack.Bands

def endpoint : Full .endpoint :=
  ((((endpoint01.append endpoint02).append endpoint03).append endpoint04).append endpoint05).append endpoint06

end HawkingRadiation.Pack.Bands
