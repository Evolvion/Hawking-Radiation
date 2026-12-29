import HawkingRadiation.PackSlice

/-! # The outer reference, bins 6 through 11 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def outerRN02 : Slice (.power .outer true) 6 12 := by
  run_tac Replay.verify (.power .outer true) 6 12

end HawkingRadiation.Pack.Bands
