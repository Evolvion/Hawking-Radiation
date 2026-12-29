import HawkingRadiation.PackSlice

/-! # The signed endpoint response, bins 16 through 20 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def endpoint04 : Slice .endpoint 16 21 := by
  run_tac Replay.verify .endpoint 16 21

end HawkingRadiation.Pack.Bands
