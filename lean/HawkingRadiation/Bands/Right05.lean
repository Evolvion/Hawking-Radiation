import HawkingRadiation.PackSlice

/-! # The right layer, bins 24 through 29 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def right05 : Slice (.power .right false) 24 30 := by
  run_tac Replay.verify (.power .right false) 24 30

end HawkingRadiation.Pack.Bands
