import HawkingRadiation.PackSlice

/-! # The signed endpoint response, bins 5 through 9 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def endpoint02 : Slice .endpoint 5 10 := by
  run_tac Replay.verify .endpoint 5 10

end HawkingRadiation.Pack.Bands
