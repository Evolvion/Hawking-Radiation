import HawkingRadiation.PackSlice

/-! # The signed endpoint response, bins 26 through 31 -/

namespace HawkingRadiation.Pack.Bands

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000
set_option Elab.async false

def endpoint06 : Slice .endpoint 26 32 := by
  run_tac Replay.verify .endpoint 26 32

end HawkingRadiation.Pack.Bands
