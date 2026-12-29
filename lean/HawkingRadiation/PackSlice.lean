import HawkingRadiation.PackBlock
import HawkingRadiation.PackEnclose

/-! # Boundaries of consecutive frequency blocks

All block declarations use these same endpoints. The first and last
marks are fixed by the analytic estimates for the omitted intervals. -/

namespace HawkingRadiation.Pack

def TestCase.mark (d : TestCase) (i : ℕ) : ℤ :=
  if i = 0 then d.start else if i = d.count then d.stop else
  match d with
  | .endpoint => Partition.point 50 i
  | .power _ _ => Partition.point 43 i

abbrev Slice (d : TestCase) (i j : ℕ) := Segment d (d.mark i) (d.mark j)

end HawkingRadiation.Pack
