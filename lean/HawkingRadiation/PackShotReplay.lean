import HawkingRadiation.PackReplay
import HawkingRadiation.PackShot

/-! # Constructing and replaying ordinary matching certificates -/

namespace HawkingRadiation.Pack
open WaveCert Lean

instance : ToExpr Route where
  toTypeExpr := mkConst ``Route
  toExpr r := mkApp6 (mkConst ``Route.mk) (toExpr r.f) (toExpr r.n) (toExpr r.m)
    (toExpr r.R) (toExpr r.core) (toExpr r.far)

namespace Replay

def ordinary (s : Site) (es : Expr) (r : Route) :
    MetaM (State × State × Expr) := do
  let a := (r.start s).result r.n 8
  let b := (r.finish s).result r.n 48
  let er := toExpr r
  let e ← equality (mkApp4 (mkConst ``endsOK) es er (toExpr a) (toExpr b)) (toExpr true)
  let ((_,v),hi) ← prove (innerMove s r) (mkApp2 (mkConst ``innerMove) es er)
    (1+1/s.H,a) r.core (toExpr r.core) 6
  let (u,hl) ← prove (layerMove r) (mkApp (mkConst ``layerMove) er)
    v s.panels (mkApp (mkConst ``Site.panels) es) 4
  let ((_,c),ho) ← prove (outerMove s r) (mkApp2 (mkConst ``outerMove) es er)
    (r.R,b) r.far (toExpr r.far) 6
  let goal := mkApp5 (mkConst ``Shot) es (toExpr r.f) (toExpr r.n) (toExpr c) (toExpr u)
  let p := mkAppN (mkConst ``shot) #[es,er,toExpr a,toExpr b,toExpr v,toExpr u,toExpr c,e,hi,hl,ho]
  return (c,u,← lemmaFor goal p)

end Replay
end HawkingRadiation.Pack
