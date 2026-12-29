import HawkingRadiation.PackSlice

/-! # The hot layer, bins 38 through 44 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def hot07 : Slice (.power .hot false) 38 45 := by
  run_tac Replay.verify (.power .hot false) 38 45

end HawkingRadiation.Pack.Bands
