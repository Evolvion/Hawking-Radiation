import HawkingRadiation.PackSlice

/-! # The outer layer, bins 18 through 23 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def outer04 : Slice (.power .outer false) 18 24 := by
  run_tac Replay.verify (.power .outer false) 18 24

end HawkingRadiation.Pack.Bands
