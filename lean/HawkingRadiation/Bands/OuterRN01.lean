import HawkingRadiation.PackSlice

/-! # The outer reference, bins 0 through 5 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def outerRN01 : Slice (.power .outer true) 0 6 := by
  run_tac Replay.verify (.power .outer true) 0 6

end HawkingRadiation.Pack.Bands
