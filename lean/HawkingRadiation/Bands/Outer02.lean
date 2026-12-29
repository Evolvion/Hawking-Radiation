import HawkingRadiation.PackSlice

/-! # The outer layer, bins 6 through 11 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def outer02 : Slice (.power .outer false) 6 12 := by
  run_tac Replay.verify (.power .outer false) 6 12

end HawkingRadiation.Pack.Bands
