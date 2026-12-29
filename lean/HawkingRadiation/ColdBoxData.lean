import HawkingRadiation.ColdWallData

/-! # Real propagation with a piecewise constant speed floor

The state is `(u,v,z,p)` where `u = Φ`, `v = h Φ' / K`, `z = Z/R` and
`p = h z' / K`. The two flux components are continuous across jumps.
The first slab is treated separately to include a regular start at zero.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox

def stepU (r R K h u v : ℝ) : ℝ :=
  let d := K*(R-r)/h
  let t := r/R
  (t*cos d+(1-t)*(sin d/d))*u + t*sin d*v

def stepV (r R K h u v : ℝ) : ℝ :=
  let d := K*(R-r)/h
  let t := r/R
  (-t*sin d+(1-t)^2*((cos d-sin d/d)/d))*u + t*(cos d-(1-t)*(sin d/d))*v

def startZ (l R K h : ℝ) : ℝ := -cos (K*(R-l)/h) / (h*R)
def startP (l R K h : ℝ) : ℝ :=
  sin (K*(R-l)/h)/(h*R)-startZ l R K h*h/(K*R)

inductive Chain (g : ℝ → ℝ) (a l A K h₁ : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | first {R : ℝ} (hA : A ≤ R) (hl : l < R) (hh : 0 < h₁)
      (hf : ∀ r ∈ Icc a R, h₁ ≤ g r) (hd : K*(R-l)/h₁ ≤ 2.81)
      (hu : 0 < stepU l R K h₁ 1 0) :
      Chain g a l A K h₁ R (stepU l R K h₁ 1 0) (stepV l R K h₁ 1 0)
        (startZ l R K h₁) (startP l R K h₁)
  | next {r R h u v z p : ℝ} (pre : Chain g a l A K h₁ r u v z p)
      (hr : r < R) (hh : 0 < h) (hf : ∀ r' ∈ Icc r R, h ≤ g r')
      (hd : K*(R-r)/h ≤ 2.81) (hu : 0 < stepU r R K h u v) :
      Chain g a l A K h₁ R (stepU r R K h u v) (stepV r R K h u v)
        (stepU r R K h z p) (stepV r R K h z p)

end HawkingRadiation.Uniform.ColdBox
