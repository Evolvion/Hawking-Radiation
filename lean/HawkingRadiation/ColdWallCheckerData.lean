import HawkingRadiation.ColdWallWitness

/-! # Exact integer inputs for the cold-wall frequency checker -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

/-- All input radii, speed floors, frequencies and upper bounds are in millionths. -/
noncomputable def val (n : ℕ) : ℝ := n/10^6

/-- Right endpoint, speed floor, and upper bound for V at the endpoint. -/
abbrev Slab := ℕ × ℕ × ℕ

/-- Upper frequency and count of initial slabs used at this frequency. -/
abbrev Bin := ℕ × ℕ

def Floors (g : ℝ → ℝ) (r : ℝ) : List Slab → Prop
  | [] => True
  | (R,h,v)::xs =>
    (∀ s ∈ Icc r (val R), val h ≤ g s) ∧ V g (val R) ≤ val v ∧ Floors g (val R) xs

end HawkingRadiation.Uniform.ColdWall.Checker
