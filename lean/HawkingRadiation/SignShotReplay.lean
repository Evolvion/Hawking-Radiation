import HawkingRadiation.PackReplay
import HawkingRadiation.SignShot

/-! # Kernel replay of one coupled endpoint trajectory -/

namespace HawkingRadiation.Pack.Replay

open Lean Schwarzschild

/-- Propose four terminal states and construct a proof of their
Schwarzschild matching certificate. Each block contains at most four
coupled steps, with literal checkpoint values. -/
def endpoint (f : Bin) (n m : ℕ) :
    MetaM (State × State × State × State × Expr) := do
  let R := Mesh.first f
  let us := mesh f m
  let a := (tail f R).result n 48
  let b := (tail f R).tangent n 48
  let y := (Schwarzschild.core f).result n 8
  let u := (Schwarzschild.core f).tangent n 8
  let ef := toExpr f
  let en := toExpr n
  let er := toExpr R
  let eu := toExpr us
  let e ← equality (mkAppN (mkConst ``Schwarzschild.endsOK)
    #[ef,en,er,eu,toExpr a,toExpr b,toExpr y,toExpr u]) (toExpr true)
  let ((_,c,t),h) ← prove (advance f n) (mkApp2 (mkConst ``advance) ef en)
    (R,a,b) us eu 4
  let goal := mkApp6 (mkConst ``Schwarzschild.Shot) ef en (toExpr c) (toExpr t) (toExpr y) (toExpr u)
  let p := mkAppN (mkConst ``Schwarzschild.shot)
    #[ef,en,er,eu,toExpr a,toExpr b,toExpr c,toExpr t,toExpr y,toExpr u,e,h]
  return (c,t,y,u,← lemmaFor goal p)

end HawkingRadiation.Pack.Replay
