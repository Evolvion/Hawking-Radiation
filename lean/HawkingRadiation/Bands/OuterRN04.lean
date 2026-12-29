import HawkingRadiation.PackSlice

/-! # The outer reference, bins 18 through 23 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def outerRN04 : Slice (.power .outer true) 18 24 := by
  run_tac Replay.verify (.power .outer true) 18 24

end HawkingRadiation.Pack.Bands
