import HawkingRadiation.ColdBoxMoments
import HawkingRadiation.WallWeightScore

/-! # Integrating polynomial bounds against Planck moments -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

namespace Score
open ColdBox

def monomial (k : ℝ) (i : ℕ) := k^i

/-- Linear combinations of moments and their spectral representatives. -/
structure Formula (f : (ℕ → ℝ) → ℝ) : Prop where
  integrable : IntegrableOn (fun k => f (monomial k)*weight k) (Ioi 0)
  mean : (∫ k in Ioi 0, f (monomial k)*weight k) = f mom

namespace Formula

variable {f g : (ℕ → ℝ) → ℝ}

theorem atom (i : ℕ) : Formula (fun J => J i) := ⟨weight_moment i,rfl⟩

theorem add (hf : Formula f) (hg : Formula g) : Formula (fun J => f J + g J) := by
  constructor
  · simp_rw [add_mul]
    exact hf.integrable.add hg.integrable
  simp_rw [add_mul,integral_add hf.integrable hg.integrable,hf.mean,hg.mean]

theorem sub (hf : Formula f) (hg : Formula g) : Formula (fun J => f J - g J) := by
  constructor
  · simp_rw [sub_mul]
    exact hf.integrable.sub hg.integrable
  simp_rw [sub_mul,integral_sub hf.integrable hg.integrable,hf.mean,hg.mean]

theorem scale (c : ℝ) (hf : Formula f) : Formula (fun J => c*f J) := by
  constructor
  · simp_rw [mul_assoc]
    exact hf.integrable.const_mul c
  simp_rw [mul_assoc,integral_const_mul,hf.mean]

end Formula

def b0 (J : ℕ → ℝ) := 1.95*J 1

theorem b0_formula : Formula b0 := by
  unfold b0
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem b0_bound : 7.47284 ≤ b0 mom := by
  unfold b0
  linarith only [mom1.1]

def b1 (J : ℕ → ℝ) := -0.25*J 0 - 0.5*J 1 + 4.07*J 2 - 0.18*J 3 - 0.0324*J 4

theorem b1_formula : Formula b1 := by
  unfold b1
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem b1_bound : 28.97 ≤ b1 mom := by
  unfold b1
  linarith only [mom0,mom1.2,mom2.1,mom3.2,mom4.2]

def b2 (J : ℕ → ℝ) := -0.4875*J 1 - 0.975*J 2 - 13.3385*J 3 - 0.351*J 4 - 0.06318*J 5

theorem b2_formula : Formula b2 := by
  unfold b2
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem b2_bound : -2178.01 ≤ b2 mom := by
  unfold b2
  linarith only [mom1.2,mom2.2,mom3.2,mom4.2,mom5.2]

def b3 (J : ℕ → ℝ) := -1.125*J 2 - 2.25*J 3 - 1.935*J 4 - 0.81*J 5 - 0.1458*J 6

theorem b3_formula : Formula b3 := by
  unfold b3
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem b3_bound : -14975.25 ≤ b3 mom := by
  unfold b3
  linarith only [mom2.2,mom3.2,mom4.2,mom5.2,mom6.2]

def p0 (J : ℕ → ℝ) := 1*J 0

theorem p0_formula : Formula p0 := by
  unfold p0
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem p0_bound : p0 mom ≤ 1 := by
  unfold p0
  linarith only [mom0]

def p1 (J : ℕ → ℝ) := -1*J 0 + 0.95*J 1 - 0.36*J 2

theorem p1_formula : Formula p1 := by
  unfold p1
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem p1_bound : p1 mom ≤ -4.1271 := by
  unfold p1
  linarith only [mom0,mom1.2,mom2.1]

def p2 (J : ℕ → ℝ) := 0.25*J 0 - 1.45*J 1 + 2.98*J 2 - 0.522*J 3 + 0.0324*J 4

theorem p2_formula : Formula p2 := by
  unfold p2
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem p2_bound : p2 mom ≤ 17.605 := by
  unfold p2
  linarith only [mom0,mom1.1,mom2.2,mom3.1,mom4.2]

def p3 (J : ℕ → ℝ) := 0.4875*J 1 - 3.525*J 2 - 3.6615*J 3 - 1.269*J 4 + 0.06318*J 5

theorem p3_formula : Formula p3 := by
  unfold p3
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem p3_bound : p3 mom ≤ -1069.58 := by
  unfold p3
  linarith only [mom1.2,mom2.1,mom3.1,mom4.1,mom5.2]

def p4 (J : ℕ → ℝ) := 1.125*J 2 + 2.25*J 3 + 1.935*J 4 + 0.81*J 5 + 0.1458*J 6

theorem p4_formula : Formula p4 := by
  unfold p4
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem p4_bound : p4 mom ≤ 14975.25 := by
  unfold p4
  linarith only [mom2.2,mom3.2,mom4.2,mom5.2,mom6.2]

def q0 (J : ℕ → ℝ) := 1*J 2 + 0.02*J 4

theorem q0_formula : Formula q0 := by
  unfold q0
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem q0_bound : q0 mom ≤ 34.38471 := by
  unfold q0
  linarith only [mom2.2,mom4.2]

def q1 (J : ℕ → ℝ) := -1*J 2 + 0.95*J 3 - 0.38*J 4 + 0.019*J 5 - 0.0072*J 6

theorem q1_formula : Formula q1 := by
  unfold q1
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem q1_bound : q1 mom ≤ -493.24 := by
  unfold q1
  linarith only [mom2.1,mom3.2,mom4.1,mom5.2,mom6.1]

def q2 (J : ℕ → ℝ) := 0.25*J 2 - 1.45*J 3 + 2.985*J 4 - 0.551*J 5 + 0.092*J 6 - 0.01044*J 7 + 0.000648*J 8

theorem q2_formula : Formula q2 := by
  unfold q2
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem q2_bound : q2 mom ≤ 2034.19 := by
  unfold q2
  linarith only [mom2.2,mom3.1,mom4.2,mom5.1,mom6.2,mom7.1,mom8.2]

def q3 (J : ℕ → ℝ) := 0.4875*J 3 - 3.525*J 4 - 3.65175*J 5 - 1.3395*J 6 - 0.01005*J 7 - 0.02538*J 8 + 0.0012636*J 9

theorem q3_formula : Formula q3 := by
  unfold q3
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem q3_bound : q3 mom ≤ -168782.65 := by
  unfold q3
  linarith only [mom3.2,mom4.1,mom5.1,mom6.1,mom7.1,mom8.1,mom9.2]

def q4 (J : ℕ → ℝ) := 1.125*J 4 + 2.25*J 5 + 1.9575*J 6 + 0.855*J 7 + 0.1845*J 8 + 0.0162*J 9 + 0.002916*J 10

theorem q4_formula : Formula q4 := by
  unfold q4
  repeat' first | exact Formula.atom _ | apply Formula.sub | apply Formula.add | apply Formula.scale

theorem q4_bound : q4 mom ≤ 5728133 := by
  unfold q4
  linarith only [mom4.2,mom5.2,mom6.2,mom7.2,mom8.2,mom9.2,mom10.2]

end Score
end HawkingRadiation.Uniform.ColdWall
