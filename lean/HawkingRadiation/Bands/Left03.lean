import HawkingRadiation.PackSlice

/-! # The left layer, bins 12 through 17 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def left03 : Slice (.power .left false) 12 18 := by
  run_tac Replay.verify (.power .left false) 12 18

end HawkingRadiation.Pack.Bands
