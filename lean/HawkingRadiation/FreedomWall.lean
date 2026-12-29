import HawkingRadiation.Wall

/-! # Lower singular value of the horizon transfer -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open Transfer

open Complex

theorem dual_lower {z w : ℂ} (h : Contractive z w) (p q : ℝ) :
    (wedge z w)^2*(p^2+q^2) ≤ (p*z.re+q*w.re)^2 + (p*z.im+q*w.im)^2 := by
  let c := p*z.re+q*w.re
  let d := p*z.im+q*w.im
  have he := h d (-c)
  have he₁ : dot z d (-c) = q*wedge z w := by unfold dot wedge c d; ring
  have he₂ : dot w d (-c) = -p*wedge z w := by unfold dot wedge c d; ring
  rw [he₁,he₂] at he
  change _ ≤ c^2+d^2
  linarith only [he]

theorem row_lower {z w : ℂ} (h : Contractive z w) (f b : ℂ) :
    wedge z w ^ 2 * (normSq f+normSq b) ≤ rowNorm f b z w := by
  rw [normSq_apply,normSq_apply,rowNorm]
  linarith only [dual_lower h f.re b.re, dual_lower h f.im b.im]

variable {g : ℝ → ℝ} {a t k : ℝ} {P Q : Solution g k (Ioi t)}

def totalRow (P : Solution g k (Ioi t)) (a : ℝ) := normSq (P.F a)+normSq (P.B a)

theorem inv_bounds (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) :
    (P.D Q a)⁻¹ ∈ Icc ((t/a)^4*totalRow P a+2*k^2*t^2) (totalRow P a+2*k^2*t^2) := by
  rw [ho.inverse_spectrum hi ht hk ha]
  have h := hi.contracts ht ha
  have he := row_lower h (P.F a) (P.B a)
  rw [hi.area ht ha,neg_sq,← pow_mul] at he
  exact ⟨add_le_add_left he _,add_le_add_left (h.row_bound _ _) _⟩

theorem D_pos (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) : 0 < P.D Q a := by
  rw [P.D_eq Q ht hk]
  exact one_div_pos.mpr (ho.W_pos hi ht hk ha)

end HawkingRadiation.Freedom
