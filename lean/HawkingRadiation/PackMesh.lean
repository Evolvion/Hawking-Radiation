import HawkingRadiation.PackMarch

/-! # Proposing radial meshes

The convergence or accuracy of this choice is not assumed. Each proposed
segment is subjected to both the physical geometry test and the full
polynomial residual test. Endpoints of the path are checked separately. -/

namespace HawkingRadiation.Pack

namespace Mesh

def first (f : Bin) : ℚ := 40/f.center

def top (f : Bin) : ℚ := f.center+f.delta

def down (q : ℚ) : ℚ := (⌊q*2^42⌋:ℚ)/2^42

def distance (f : Bin) (g : Charge) (r : ℚ) : ℚ :=
  let p := g.num r
  let a := (r-1)/4
  let b := p/(2*(2*g.a*r+g.b))
  let c := (15/4)*p/(r^2*top f)
  down (min a (min b c))

def radial (f : Bin) (g : Charge) (stop : ℚ) (m : ℕ) (up : Bool) :
    ℕ → ℚ → List (ℚ × ℕ)
  | 0,_ => []
  | j+1,r =>
    if r = stop then [] else
    let d := distance f g r
    let s := if up then min (r+d) stop else max (r-d) stop
    (s,m)::radial f g stop m up j s

def inward (f : Bin) (g : Charge) (stop : ℚ) (m : ℕ) :=
  radial f g stop m false 200 (first f)

def outward (f : Bin) (g : Charge) (start stop : ℚ) (m : ℕ) :=
  radial f g stop m true 114 start

end Mesh
end HawkingRadiation.Pack
