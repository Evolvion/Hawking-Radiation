import HawkingRadiation.PackSlice

/-! # The hot reference, bins 25 through 31 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def hotRN05 : Slice (.power .hot true) 25 32 := by
  run_tac Replay.verify (.power .hot true) 25 32

end HawkingRadiation.Pack.Bands
