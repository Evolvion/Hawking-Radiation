import HawkingRadiation.PackSlice

/-! # The right reference, bins 30 through 36 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def rightRN06 : Slice (.power .right true) 30 37 := by
  run_tac Replay.verify (.power .right true) 30 37

end HawkingRadiation.Pack.Bands
