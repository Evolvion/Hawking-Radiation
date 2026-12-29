import HawkingRadiation.PackSlice

/-! # The hot reference, bins 32 through 37 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def hotRN06 : Slice (.power .hot true) 32 38 := by
  run_tac Replay.verify (.power .hot true) 32 38

end HawkingRadiation.Pack.Bands
