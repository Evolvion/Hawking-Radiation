import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Checking positivity of a univariate integer polynomial on the positive
half-line by recentering Horner's scheme. -/
namespace HawkingRadiation.Uniform.Warm.Poly

def eval (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::p => a + x*eval x p

def offset (b : ℤ) : List ℤ → List ℤ
  | [] => [b]
  | a::p => (b+a)::p

def mulLinear (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::p => (c*a)::offset a (mulLinear c p)

def shift (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::p => offset a (mulLinear c (shift c p))

def lower (w : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a+w*min 0 (lower w p)

def test (p : List ℤ) (c : ℤ) : List ℤ → Bool
  | [] => (shift c p).all (fun a => decide (0 ≤ a))
  | d::ds => decide (0 ≤ lower (d-c) (shift c p)) && test p d ds

lemma eval_offset (x : ℝ) (b : ℤ) (p : List ℤ) :
    eval x (offset b p) = b + eval x p := by
  cases p <;> simp [eval, offset, add_assoc]

lemma eval_mulLinear (x : ℝ) (c : ℤ) (p : List ℤ) :
    eval x (mulLinear c p) = (c+x)*eval x p := by
  induction p with
  | nil => simp [eval,mulLinear]
  | cons a p ih =>
    rw [mulLinear,eval,eval_offset,ih,eval]
    push_cast
    ring

lemma eval_shift (x : ℝ) (c : ℤ) (p : List ℤ) :
    eval x (shift c p) = eval (c+x) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [shift,eval_offset,eval_mulLinear,ih,eval]

lemma lower_eval {x : ℝ} {w : ℤ} (hx : 0 ≤ x) (hw : x ≤ w) (p : List ℤ) :
    (lower w p : ℝ) ≤ eval x p := by
  induction p with
  | nil => simp [eval,lower]
  | cons a p ih =>
    rw [lower,eval]
    push_cast
    exact add_le_add_right ((mul_le_mul_of_nonpos_right hw (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ih) hx)) _

lemma nonneg {x : ℝ} (hx : 0 ≤ x) (p : List ℤ)
    (h : p.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ eval x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [eval]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

theorem sound (p : List ℤ) {x : ℝ} (ds : List ℤ) {c : ℤ} (hx : c ≤ x)
    (h : test p c ds = true) : 0 ≤ eval x p := by
  induction ds generalizing c with
  | nil =>
    have hh := nonneg (sub_nonneg.mpr hx) _ h
    rwa [eval_shift, add_sub_cancel] at hh
  | cons d ds ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases le_total (d:ℝ) x with hd|hd
    · exact ih hd h.2
    have hh := lower_eval (sub_nonneg.mpr hx)
      (show x-c ≤ ((d-c:ℤ):ℝ) by push_cast; linarith) (shift c p)
    rw [eval_shift, add_sub_cancel] at hh
    exact le_trans (by exact_mod_cast h.1) hh

end HawkingRadiation.Uniform.Warm.Poly
