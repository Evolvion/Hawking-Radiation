import HawkingRadiation.PackSlice

/-! # The hot reference, bins 12 through 18 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def hotRN03 : Slice (.power .hot true) 12 19 := by
  run_tac Replay.verify (.power .hot true) 12 19

end HawkingRadiation.Pack.Bands
