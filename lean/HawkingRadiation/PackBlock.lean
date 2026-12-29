import HawkingRadiation.PackClaim
import HawkingRadiation.PackShotReplay
import HawkingRadiation.SignShotReplay
import HawkingRadiation.PackQuotient

/-! # Elaboration of a block of verified integrals

The program proposes the matching polynomials and the partial sums.
It produces literal proof terms for each chunk, the endpoint products
and the application of the corresponding analytical theorem. No execution
of this program is needed in order to check the resulting proof terms. -/

namespace HawkingRadiation.Pack

open Lean

instance : ToExpr Sample where
  toTypeExpr := mkConst ``Sample
  toExpr
    | .hot => mkConst ``Sample.hot
    | .outer => mkConst ``Sample.outer
    | .left => mkConst ``Sample.left
    | .right => mkConst ``Sample.right

instance : ToExpr TestCase where
  toTypeExpr := mkConst ``TestCase
  toExpr
    | .power s ref => mkApp2 (mkConst ``TestCase.power) (toExpr s) (toExpr ref)
    | .endpoint => mkConst ``TestCase.endpoint

namespace Replay

def claim (d : TestCase) (f : Bin) (z : ℤ) (proof : Expr) : MetaM Expr :=
  lemmaFor (mkApp4 (mkConst ``Claim) (toExpr d) (toExpr f.a) (toExpr f.b) (toExpr z)) proof

def ordinaryClaim (s : Sample) (ref : Bool) (f : Bin) : MetaM (ℤ × Expr) := do
  let r := s.path ref f
  let es := mkApp2 (mkConst ``Sample.data) (toExpr s) (toExpr ref)
  let (c,u,h) ← ordinary (s.data ref) es r
  let A := Quotient.reciprocal (product c u)
  let B := Planck.propose f s.temperature
  let z := amount f A B
  let args := #[toExpr s,toExpr ref,toExpr f,toExpr r.n,toExpr c,toExpr u,toExpr A,toExpr B,toExpr z]
  let e ← equality (mkAppN (mkConst ``powerCheck) args) (toExpr true)
  let p := mkAppN (mkConst ``Claim.power) (args ++ #[h,e])
  return (z,← claim (.power s ref) f z p)

def endpointClaim (f : Bin) : MetaM (ℤ × Expr) := do
  let (n,m) := Schwarzschild.orders f
  let (c,t,y,u,h) ← endpoint f n m
  let q := product c y
  let a := Quotient.reciprocal q
  let A := Quotient.change q (changeCode c t y u) a
  let B := Planck.propose f 1
  let z := amount f A B
  let args := #[toExpr c,toExpr t,toExpr y,toExpr u,toExpr a,toExpr A,toExpr B,toExpr z]
  let e ← equality (mkAppN (mkConst ``signCheck) (#[toExpr f] ++ args)) (toExpr true)
  let p := mkAppN (mkConst ``Claim.endpoint) (#[toExpr f,toExpr n] ++ args ++ #[h,e])
  return (z,← claim .endpoint f z p)

def single (d : TestCase) (f : Bin) : MetaM (ℤ × Expr) :=
  match d with
  | .power s ref => ordinaryClaim s ref f
  | .endpoint => endpointClaim f
/-- Half-open bin indices. The type of the enclosing declaration
determines the exact physical interval that must be covered. -/
def block (d : TestCase) (start stop : ℕ) : MetaM Expr := do
  unless start < stop && stop ≤ d.count do throwError "invalid frequency block"
  let a := d.bin start
  let (z,h) ← single d a
  let mut total := z
  let mut proof := h
  let mut j := a.b
  for i in [start+1:stop] do
    let f := d.bin i
    unless j == f.a do throwError "non-adjacent frequency intervals"
    let (b,g) ← single d f
    let p := mkAppN (mkConst ``Claim.add) #[toExpr d,toExpr a.a,toExpr j,toExpr f.b,
      toExpr total,toExpr b,proof,g]
    total := total+b
    j := f.b
    proof ← claim d ⟨a.a,j⟩ total p
  return mkApp5 (mkConst ``Segment.mk) (toExpr d) (toExpr a.a) (toExpr j) (toExpr total) proof

def verify (d : TestCase) (start stop : ℕ) : Elab.Tactic.TacticM Unit := do
  let proof ← block d start stop
  Elab.Tactic.closeMainGoalUsing `verify (fun _ _ => pure proof)

end Replay
end HawkingRadiation.Pack
