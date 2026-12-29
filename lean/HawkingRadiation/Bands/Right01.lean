import HawkingRadiation.PackSlice

/-! # The right layer, bins 0 through 5 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def right01 : Slice (.power .right false) 0 6 := by
  run_tac Replay.verify (.power .right false) 0 6

end HawkingRadiation.Pack.Bands
