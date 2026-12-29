import HawkingRadiation.PackSlice

/-! # The hot reference, bins 19 through 24 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def hotRN04 : Slice (.power .hot true) 19 25 := by
  run_tac Replay.verify (.power .hot true) 19 25

end HawkingRadiation.Pack.Bands
