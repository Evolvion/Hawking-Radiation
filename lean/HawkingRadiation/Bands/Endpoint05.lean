import HawkingRadiation.PackSlice

/-! # The signed endpoint response, bins 21 through 25 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def endpoint05 : Slice .endpoint 21 26 := by
  run_tac Replay.verify .endpoint 21 26

end HawkingRadiation.Pack.Bands
