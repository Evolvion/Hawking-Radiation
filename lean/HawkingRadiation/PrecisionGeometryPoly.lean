import HawkingRadiation.Optimum

/-!
# Exact polynomial certificates on the normalized interval

Coefficients are signed integers in ascending degree, with a common
power of ten as denominator. The kernel checks coefficient identities
and the sum of absolute coefficients. The bound is valid simultaneously
for every real argument of absolute value at most one.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision

structure Poly where
  digits : ℕ
  coeff : List ℤ

namespace Poly

def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::p => a + x*horner x p

def eval (p : Poly) (x : ℝ) : ℝ := horner x p.coeff / 10^p.digits

def point (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a + x*point x p

def mass : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs + mass p

def scale (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | b::q => (a*b)::scale a q

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def product : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (scale a q) (0::product p q)

def dx (i : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::p => (i*a)::dx (i+1) p

def C (n : ℤ) : Poly := ⟨0,[n]⟩
def X : Poly := ⟨0,[0,1]⟩

def align (p : Poly) (k : ℕ) := scale (10^(k-p.digits)) p.coeff

instance : Add Poly := ⟨fun p q =>
  let k := max p.digits q.digits
  ⟨k,plus (align p k) (align q k)⟩⟩
instance : Neg Poly := ⟨fun p => ⟨p.digits,scale (-1) p.coeff⟩⟩
instance : Sub Poly := ⟨fun p q => p + -q⟩
instance : Mul Poly := ⟨fun p q => ⟨p.digits+q.digits,product p.coeff q.coeff⟩⟩

def diff (p : Poly) : Poly := ⟨p.digits,dx 1 p.coeff.tail⟩

def small (p : Poly) (n : ℕ) : Bool := decide (mass p.coeff * 10^n ≤ 10^p.digits)

/-- A rational upper bound on the absolute value over the whole interval. -/
def bounded (p : Poly) (a b : ℕ) : Bool := decide (mass p.coeff * b ≤ a * 10^p.digits)

/-- The polynomial in the actual charge coordinate. -/
def atC (p : Poly) (c : ℝ) : ℝ := p.eval (8*c-1)

variable {x c : ℝ}

theorem horner_point (a : ℤ) (p : List ℤ) : horner a p = point a p := by
  induction p with
  | nil => simp [horner,point]
  | cons b p ih => simp [horner,point,ih]

theorem eval_point (p : Poly) (a : ℤ) :
    p.eval a = (point a p.coeff : ℝ) / 10^p.digits := by rw [eval,horner_point]

theorem horner_bound (p : List ℤ) (hx : |x| ≤ 1) : |horner x p| ≤ (mass p : ℝ) := by
  induction p with
  | nil => simp [horner,mass]
  | cons a p ih =>
    rw [horner,mass,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

theorem small_spec {p : Poly} {n : ℕ} (h : small p n = true) (hx : |x| ≤ 1) :
    |p.eval x| ≤ 1/10^n := by
  rw [eval,abs_div,abs_of_pos (by positivity : 0 < (10:ℝ)^p.digits),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hh := of_decide_eq_true h
  refine (mul_le_mul_of_nonneg_right (horner_bound p.coeff hx) (by positivity :
    0 ≤ (10:ℝ)^n)).trans ?_
  exact_mod_cast hh

theorem bounded_spec {p : Poly} {a b : ℕ} (h : bounded p a b = true)
    (hb : 0 < b) (hx : |x| ≤ 1) : |p.eval x| ≤ (a:ℝ)/b := by
  rw [eval,abs_div,abs_of_pos (by positivity : 0 < (10:ℝ)^p.digits),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := of_decide_eq_true h
  refine (mul_le_mul_of_nonneg_right (horner_bound p.coeff hx) (by positivity :
    0 ≤ (b:ℝ))).trans ?_
  exact_mod_cast hh

theorem normalize (hc : c ∈ Icc (0:ℝ) (1/4)) : |8*c-1| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩

theorem horner_scale (x : ℝ) (a : ℤ) (p : List ℤ) :
    horner x (scale a p) = (a:ℝ)*horner x p := by
  induction p with
  | nil => simp [horner,scale]
  | cons b p ih =>
    rw [scale,horner,ih,horner,Int.cast_mul]
    ring

theorem horner_plus (x : ℝ) (p q : List ℤ) :
    horner x (plus p q) = horner x p + horner x q := by
  induction p generalizing q with
  | nil => simp [horner,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [horner,plus]
    | cons b q =>
      rw [plus,horner,ih,horner,horner,Int.cast_add]
      ring

theorem horner_product (x : ℝ) (p q : List ℤ) :
    horner x (product p q) = horner x p * horner x q := by
  induction p with
  | nil => simp [horner,product]
  | cons a p ih =>
    rw [product,horner_plus,horner_scale,horner,ih,horner,Int.cast_zero]
    ring

theorem horner_align (x : ℝ) (p : Poly) {k : ℕ} (hk : p.digits ≤ k) :
    horner x (align p k) / 10^k = p.eval x := by
  rw [align,horner_scale,Int.cast_pow,Int.cast_ofNat,eval]
  rw [div_eq_div_iff (by positivity) (by positivity),mul_right_comm,
    ← pow_add,Nat.sub_add_cancel hk,mul_comm]

@[simp] theorem eval_C (a : ℤ) (x : ℝ) : (C a).eval x = a := by
  simp [C,eval,horner]

@[simp] theorem eval_X (x : ℝ) : X.eval x = x := by simp [X,eval,horner]

@[simp] theorem eval_add (p q : Poly) (x : ℝ) :
    (p+q).eval x = p.eval x + q.eval x := by
  let k := max p.digits q.digits
  change horner x (plus (align p k) (align q k)) / 10^k = _
  rw [horner_plus,add_div,horner_align _ _ (le_max_left _ _),horner_align _ _ (le_max_right _ _)]

@[simp] theorem eval_neg (p : Poly) (x : ℝ) : (-p).eval x = -p.eval x := by
  change horner x (scale (-1) p.coeff) / 10^p.digits = _
  rw [horner_scale,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div,eval]

@[simp] theorem eval_sub (p q : Poly) (x : ℝ) :
    (p-q).eval x = p.eval x - q.eval x := by
  change (p + -q).eval x = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] theorem eval_mul (p q : Poly) (x : ℝ) :
    (p*q).eval x = p.eval x * q.eval x := by
  change horner x (product p.coeff q.coeff) / 10^(p.digits+q.digits) = _
  rw [horner_product,pow_add,mul_div_mul_comm,eval,eval]

private theorem horner_deriv_aux (p : List ℤ) (x : ℝ) :
    ∃ d, HasDerivAt (fun y => horner y p) d x ∧
      ∀ i, horner x (dx i p) = (i:ℝ)*horner x p + x*d := by
  induction p with
  | nil =>
    refine ⟨0,hasDerivAt_const _ _,?_⟩
    simp [horner,dx]
  | cons a p ih =>
    obtain ⟨d,hd,h⟩ := ih
    refine ⟨_, ((hasDerivAt_id' x).fun_mul hd).const_add (a:ℝ), ?_⟩
    intro i
    rw [dx,horner,h,horner,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
    ring

theorem horner_deriv (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y => horner y p) (horner x (dx 1 p.tail)) x := by
  cases p with
  | nil => exact hasDerivAt_const _ _
  | cons a p =>
    obtain ⟨d,hd,h⟩ := horner_deriv_aux p x
    refine (((hasDerivAt_id' x).fun_mul hd).const_add (a:ℝ)).congr_deriv ?_
    rw [List.tail_cons,h,Nat.cast_one]

theorem deriv (p : Poly) (x : ℝ) : HasDerivAt p.eval (p.diff.eval x) x :=
  (horner_deriv p.coeff x).div_const _

theorem deriv_atC (p : Poly) (c : ℝ) : HasDerivAt p.atC (8 * p.diff.atC c) c := by
  refine ((p.deriv (8*c-1)).scomp c
    (((hasDerivAt_id' c).const_mul 8).sub_const 1)).congr_deriv ?_
  rw [mul_one,smul_eq_mul,atC]

theorem left (p : Poly) : p.atC 0 = (point (-1) p.coeff : ℝ) / 10^p.digits := by
  rw [atC,show (8:ℝ)*0-1 = ((-1:ℤ):ℝ) by norm_num,p.eval_point]

theorem right (p : Poly) : p.atC (1/4) = (point 1 p.coeff : ℝ) / 10^p.digits := by
  rw [atC,show (8:ℝ)*(1/4)-1 = ((1:ℤ):ℝ) by norm_num,p.eval_point]

end Poly

end HawkingRadiation.Precision
