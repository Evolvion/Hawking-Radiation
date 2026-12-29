import HawkingRadiation.Wall

/-! # Backward transfer of the field evaluation row

A real adjoint solution gives a deterministic expression for the loss
of the incoming field at a wall. It suffices to propagate a single
row, with terminal value (1,0). Its norm decreases in inward optical
length at a rate proportional to the squared second component.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a t r : ℝ} {Q : Solution g k (Ioi t)}

namespace Solution

def terminal (Q : Solution g k (Ioi t)) (a : ℝ) :=
  Q.mix (Q.im.u a) (-Q.re.u a)

def rowA (Q : Solution g k (Ioi t)) (a r : ℝ) := r^2 * (Q.terminal a).v r / t^2
def rowB (Q : Solution g k (Ioi t)) (a r : ℝ) := -(r^2 * (Q.terminal a).u r) / t^2
def rowEnergy (Q : Solution g k (Ioi t)) (a r : ℝ) :=
  Q.rowA a r ^ 2 + Q.rowB a r ^ 2

theorem rowEnergy_eq (Q : Solution g k (Ioi t)) (a r : ℝ) :
    Q.rowEnergy a r = r^4 * (Q.terminal a).energy r / t^4 := by
  unfold rowEnergy rowA rowB Wave.energy
  ring

theorem drowA (Q : Solution g k (Ioi t)) (a : ℝ) (hr : t < r) :
    HasDerivAt (Q.rowA a) (k * Q.rowB a r / g r) r := by
  apply (((Q.terminal a).dflux hr).div_const (t^2)).congr_deriv
  unfold rowB
  ring

theorem drowB (Q : Solution g k (Ioi t)) (a : ℝ) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (Q.rowB a) (2 * Q.rowB a r / r - k * Q.rowA a r / g r) r := by
  have hr₀ := ht.trans hr
  apply ((((hasDerivAt_id' r).fun_pow 2).fun_mul
    ((Q.terminal a).du hr)).neg.div_const (t^2)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, rowA, rowB, div_eq_mul_inv]
  field_simp
  ring

theorem drowEnergy (Q : Solution g k (Ioi t)) (a : ℝ) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (Q.rowEnergy a) (4 * Q.rowB a r ^ 2 / r) r := by
  apply (((Q.drowA a hr).fun_pow 2).fun_add ((Q.drowB a ht hr).fun_pow 2)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end Solution

namespace Incoming

theorem row_at_wall (h : Incoming Q) (ht : 0 < t) (ha : t < a) :
    Q.rowA a a = 1 ∧ Q.rowB a a = 0 := by
  have hp := ht.trans ha
  have he := h.area ht ha
  simp only [wedge, Solution.field, Solution.velocity] at he
  simp only [Solution.rowA, Solution.rowB, Solution.terminal, Solution.mix, Wave.combine]
  constructor
  · rw [div_eq_iff (by positivity : t^2 ≠ 0)]
    field_simp at he
    linarith
  · ring

theorem row_bounds (h : Incoming Q) (ht : 0 < t) (ha : t < a) (hr : r ∈ Ioc t a) :
    Complex.normSq (Q.field a) ≤ Q.rowEnergy a r ∧ Q.rowEnergy a r ≤ 1 := by
  constructor
  · have h₀ (w : Wave g k (Ioi t)) (x : ℝ) :
        Q.rowA a x * w.u x + Q.rowB a x * w.v x =
          w.wronskian (Q.terminal a) x / t^2 := by
      unfold Solution.rowA Solution.rowB Wave.wronskian
      ring
    have h₁ (w : Wave g k (Ioi t)) :
        Q.rowA a r * w.u r + Q.rowB a r * w.v r = w.u a := by
      rw [h₀, w.wronskian_eq _ (convex_Ioi t) (Ioi_subset_Ioi ht.le) hr.1 ha, ← h₀,
        (h.row_at_wall ht ha).1, (h.row_at_wall ht ha).2, one_mul, zero_mul, add_zero]
    have hc := (h.contracts ht hr.1).dual (Q.rowA a r) (Q.rowB a r)
    simp only [Solution.field, Solution.velocity, h₁] at hc
    simpa only [Complex.normSq_apply, Solution.field, Solution.rowEnergy, sq] using hc
  · have h₀ := (Q.terminal a).inward_contraction (convex_Ioi t)
      (Ioi_subset_Ioi ht.le) hr.1 ha hr.2
    have he : Q.rowEnergy a r ≤ Q.rowEnergy a a := by
      rw [Q.rowEnergy_eq, Q.rowEnergy_eq]
      exact div_le_div_of_nonneg_right h₀ (by positivity)
    rw [Solution.rowEnergy, Solution.rowEnergy, (h.row_at_wall ht ha).1,
      (h.row_at_wall ht ha).2, one_pow, zero_pow (by norm_num), add_zero] at he
    exact he

end Incoming
end HawkingRadiation.Transfer
