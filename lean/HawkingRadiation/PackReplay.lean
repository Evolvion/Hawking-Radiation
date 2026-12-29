import HawkingRadiation.PackRun

/-! # Kernel checking with literal intermediate states

The numerical proposal is evaluated only to *choose* intermediate states.
Each chunk is justified by a separate proof by reflexivity. Replay checks
all the chunk equalities and their composition without running the elaborator. -/

namespace HawkingRadiation.Pack

theorem run_split {α β : Type} {step : α → β → Option β} {a b c : β}
    (xs : List α) (k : ℕ) (h : run step a (xs.take k) = some b)
    (g : run step b (xs.drop k) = some c) : run step a xs = some c := by
  simpa only [List.take_append_drop] using run_append h g

open Lean Meta

instance : ToExpr State where
  toTypeExpr := mkConst ``State
  toExpr s := mkApp4 (mkConst ``State.mk) (toExpr s.a) (toExpr s.b) (toExpr s.c) (toExpr s.d)

instance : ToExpr Bin where
  toTypeExpr := mkConst ``Bin
  toExpr f := mkApp2 (mkConst ``Bin.mk) (toExpr f.a) (toExpr f.b)

instance : ToExpr Charge where
  toTypeExpr := mkConst ``Charge
  toExpr g := mkApp3 (mkConst ``Charge.mk) (toExpr g.a) (toExpr g.b) (toExpr g.c)

namespace Replay

def lemmaFor (goal proof : Expr) : MetaM Expr := do
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] goal proof
  return mkConst name

def equality (lhs rhs : Expr) : MetaM Expr := do
  lemmaFor (← mkEq lhs rhs) (← mkEqRefl rhs)

variable {α β : Type} [ToExpr β]

def checked (step : α → β → Option β) (es : Expr) (a : β)
    (xs : List α) (ex : Expr) : MetaM (β × Expr) := do
  let some b := run step a xs | throwError "radial step failed its residual check"
  let lhs ← mkAppM ``run #[es,toExpr a,ex]
  let rhs ← mkAppM ``Option.some #[toExpr b]
  return (b, ← equality lhs rhs)

/-- Chunking is only for controlling memory. The final statement
refers to the entire list of steps in its original order. -/
def chunks (step : α → β → Option β) (es : Expr) (size : ℕ) :
    ℕ → β → List α → Expr → MetaM (β × Expr)
  | 0,a,xs,ex => checked step es a xs ex
  | i+1,a,xs,ex => do
    if xs.length ≤ size then return ← checked step es a xs ex
    let lows ← mkAppM ``List.take #[toExpr size,ex]
    let highs ← mkAppM ``List.drop #[toExpr size,ex]
    let (b,p) ← checked step es a (xs.take size) lows
    let (c,q) ← chunks step es size i b (xs.drop size) highs
    return (c,← mkAppM ``run_split #[ex,toExpr size,p,q])

def prove (step : α → β → Option β) (es : Expr) (a : β)
    (xs : List α) (ex : Expr) (size : ℕ) : MetaM (β × Expr) :=
  chunks step es size xs.length a xs ex

end Replay
end HawkingRadiation.Pack
