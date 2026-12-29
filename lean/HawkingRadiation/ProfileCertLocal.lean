import HawkingRadiation.ProfileCertGrid
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The real invariants attached to a panel

Residuals are with respect to the local variable y, so the width h
is included in every differential test. The singular logistic coefficient
is cleared before testing, including on the two constant end strips. -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert

def δ : ℝ := 1/(tol:ℝ)
theorem δ_eq : δ = 1/(10:ℝ)^42 := by norm_num [δ,tol]
theorem δ_pos : 0 < δ := by rw [δ_eq]; positivity

structure Params where
  c : ℝ
  d : ℝ
  L : ℝ
  τ : ℝ

def Params.r (u : Params) (x : ℝ) := u.c + u.d*x

structure Point where
  x : ℝ
  P : ℝ
  A : ℝ
  X : ℝ
  Y : ℝ

structure Trial where
  l : ℝ
  h : ℝ
  P : ℝ → ℝ
  A : ℝ → ℝ
  X : ℝ → ℝ
  Y : ℝ → ℝ
  T : ℝ → ℝ

namespace Trial

def x (p : Trial) (y : ℝ) := p.l + p.h*y

def atPoint (p : Trial) (y : ℝ) : Point := ⟨p.x y,p.P y,p.A y,p.X y,p.Y y⟩

def side (p : Trial) (pos : Bool) := if pos then p.l+p.h else p.l

structure Local (p : Trial) (u : Params) (pos : Bool) : Prop where
  width : 0 < p.h
  right : pos = true → 0 ≤ p.l ∧ p.l+p.h ≤ 1 ∧ ∀ y ∈ Icc (0:ℝ) 1, p.P y ∈ Icc (-1:ℝ) (3/4)
  left : pos = false → -1 ≤ p.l ∧ p.l+p.h ≤ 0 ∧ ∀ y ∈ Icc (0:ℝ) 1, p.P y ∈ Icc (1/4:ℝ) 2
  lapse : ∀ y ∈ Icc (0:ℝ) 1, p.A y ∈ Icc (1/2:ℝ) 2
  X : ∀ y ∈ Icc (0:ℝ) 1, p.X y ∈ Icc (1/2:ℝ) 128
  Y : ∀ y ∈ Icc (0:ℝ) 1, |p.Y y| ≤ 256
  T : ∀ y ∈ Icc (0:ℝ) 1, |p.T y| ≤ 8
  dP : Differentiable ℝ p.P
  dA : Differentiable ℝ p.A
  dX : Differentiable ℝ p.X
  dY : Differentiable ℝ p.Y
  cutoff : ∀ y ∈ Icc (0:ℝ) 1,
    |(1-p.x y^2)^2 * deriv p.P y + 2*p.h*(1+p.x y^2)*p.P y*(1-p.P y)| ≤
      p.h * (1-(p.side pos)^2)^2 * δ
  amp : ∀ y ∈ Icc (0:ℝ) 1,
    |deriv p.A y + u.L * deriv p.P y * p.A y| ≤ p.h*δ
  metricX : ∀ y ∈ Icc (0:ℝ) 1, let r := u.r (p.x y)
    |r^2 * deriv p.X y + 5*u.d*p.h*r*p.X y + p.h*p.A y*p.Y y| ≤ p.h*δ
  metricY : ∀ y ∈ Icc (0:ℝ) 1, let r := u.r (p.x y)
    |p.A y*r * deriv p.Y y - 20*p.h*u.d^2*r*p.X y - 5*p.h*u.d*p.A y*p.Y y +
      2*p.h*u.d*p.A y^2*r^2| ≤ p.h*δ
  optical : ∀ y ∈ Icc (0:ℝ) 1, |p.T y*p.X y - p.A y*u.r (p.x y)| ≤ δ

end Trial

def D : ℝ := S
theorem D_pos : 0 < D := by norm_num [D,S]
theorem D_ne : D ≠ 0 := D_pos.ne'

def unit (i : ℤ) := (i:ℝ)/D

theorem unit_mul (i : ℤ) : unit i * D = (i:ℝ) := div_mul_cancel₀ _ D_ne
theorem unit_add (i j : ℤ) : unit (i+j) = unit i + unit j := by
  simp [unit,add_div]
theorem unit_neg (i : ℤ) : unit (-i) = -unit i := by
  simp [unit,neg_div]
theorem unit_self : unit S = 1 := div_self D_ne

theorem unit_mono : Monotone unit :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) D_pos.le

theorem unit_strict : StrictMono unit :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) D_pos

theorem unit_zero : unit 0 = 0 := by simp [unit]

namespace Series

def poly (p : List ℤ) (x : ℝ) := val x p / D

theorem value_norm {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (p : List ℤ) :
    |val x p| ≤ (cost p:ℝ) := by
  induction p with
  | nil => simp [cost,val]
  | cons a p ih =>
    rw [val,cost,Nat.cast_add]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_mul hx.2 ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem bound_spec {p : List ℤ} {l u : ℤ} (hb : bound p l u = true)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : poly p x ∈ Icc (unit l) (unit u) := by
  simp only [bound,Bool.and_eq_true,decide_eq_true_eq] at hb
  have he : |val x p - (p.headD 0:ℝ)| ≤ (cost p.tail:ℝ) := by
    cases p with
    | nil => simp [val,cost]
    | cons a p =>
      simp only [val,List.headD_cons,List.tail_cons,add_sub_cancel_left,abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_mul hx.2 (value_norm hx p) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hl : (l:ℝ) + (cost p.tail:ℝ) ≤ p.headD 0 := by exact_mod_cast hb.1
  have hu : (p.headD 0:ℝ) + (cost p.tail:ℝ) ≤ u := by exact_mod_cast hb.2
  exact ⟨div_le_div_of_nonneg_right (by linarith only [hl,(abs_le.mp he).1]) D_pos.le,
    div_le_div_of_nonneg_right (by linarith only [hu,(abs_le.mp he).2]) D_pos.le⟩

theorem weighted_eq (x : ℝ) (p : List ℤ) (m : ℕ) :
    val x (weighted m p) = (m:ℝ) * val x p + x * val x (diff p) := by
  induction p generalizing m with
  | nil => simp [weighted,diff,val]
  | cons a p ih =>
    simp only [weighted,val,diff,List.tail_cons]
    rw [ih (m+1),ih 1]
    push_cast
    ring

theorem value_deriv (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y => val y p) (val x (diff p)) x := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    rw [show val x (diff (a::p)) = 1 * val x p + x * val x (diff p) by
      rw [diff,List.tail_cons,weighted_eq,Nat.cast_one]]
    exact ((hasDerivAt_id' x).fun_mul ih).const_add (a:ℝ)

theorem poly_diff (p : List ℤ) : Differentiable ℝ (poly p) :=
  fun x => ((value_deriv p x).div_const D).differentiableAt

theorem D_mul_poly (p : List ℤ) (x : ℝ) : D * poly p x = val x p :=
  mul_div_cancel₀ _ D_ne

theorem D_mul_deriv (p : List ℤ) (x : ℝ) : D * deriv (poly p) x = val x (diff p) := by
  unfold poly
  rw [((value_deriv p x).div_const D).deriv]
  exact mul_div_cancel₀ _ D_ne

theorem first_poly (p : List ℤ) : poly p 0 = unit (p.headD 0) := by
  cases p <;> simp [poly,val,unit]

theorem last_poly (p : List ℤ) : poly p 1 = unit p.sum := by
  suffices val 1 p = p.sum by rw [poly,this,unit]
  induction p with
  | nil => simp [val]
  | cons a p ih => simp [val,ih]

end Series

def Box.real (b : Box) : Params := ⟨unit b.c,unit b.d,unit b.L,unit b.τ⟩

def State.real (s : State) : Point :=
  ⟨unit s.coord,unit s.P,unit s.A,unit s.X,unit s.Y⟩

namespace Panel
open Series

def real (p : Panel) : Trial :=
  ⟨unit p.l,unit p.h,poly p.P,poly p.A,poly p.X,poly p.Y,poly p.T⟩

theorem first_eq (p : Panel) : p.real.atPoint 0 = p.first.real := by
  simp [Trial.atPoint,Trial.x,real,first,State.real,first_poly]

theorem last_eq (p : Panel) : p.real.atPoint 1 = p.last.real := by
  simp [Trial.atPoint,Trial.x,real,last,State.real,last_poly,unit_add]

theorem small_spec {v : Block} {x r : ℝ} {a : ℤ}
    (hv : v.valid bits x r) (hx : x ∈ Icc (0:ℝ) 1) (ht : small v a = true) :
    |r| ≤ (a:ℝ)*δ := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h := hv.bound hx ht.2
  refine h.trans ?_
  rw [δ,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num [tol] : (0:ℝ) < tol)]
  have he := Nat.div_mul_le_self a.toNat (count*tol)
  have he' : (a.toNat / (count*tol) * (count*tol) : ℕ) ≤ a := by
    exact Int.ofNat_le.mpr he |>.trans (Int.toNat_of_nonneg ht.1).le
  rw [mul_comm (count:ℝ),mul_assoc]
  have hc := (Int.cast_le (R := ℝ)).mpr he'
  push_cast at hc
  exact hc

end Panel
end HawkingRadiation.ProfileCert
