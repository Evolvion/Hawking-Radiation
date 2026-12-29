import HawkingRadiation.PackSlice

/-! # The right reference, bins 12 through 17 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def rightRN03 : Slice (.power .right true) 12 18 := by
  run_tac Replay.verify (.power .right true) 12 18

end HawkingRadiation.Pack.Bands
