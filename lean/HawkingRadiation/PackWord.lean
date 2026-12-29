import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exact signed polynomial tests with one integer evaluation

A block of width w stores an integer coefficient in offset form. The kernel
reduces the integer operations, including the mask, on arbitrary precision
naturals. The lemmas below do not require any machine-size assumption. -/
namespace HawkingRadiation.Pack

/-- A natural with one unit in each of n base-B positions. -/
def ones (B n : ℕ) : ℕ := (B^n-1)/(B-1)

theorem ones_mul {B : ℕ} (_h : 1 < B) (n : ℕ) :
    ones B n * (B-1) = B^n-1 := by
  apply Nat.div_mul_cancel
  simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one B (one_dvd n)

@[simp] theorem ones_zero (B : ℕ) : ones B 0 = 0 := by simp [ones]

theorem ones_cat {B : ℕ} (h : 1 < B) (n m : ℕ) :
    ones B (n+m) = ones B n + B^n * ones B m := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < B-1 by omega)
  rw [ones_mul h,add_mul,mul_assoc,ones_mul h,ones_mul h,pow_add,Nat.mul_sub,mul_one]
  have hn := Nat.one_le_pow n B (by omega)
  have hm := Nat.one_le_pow m B (by omega)
  have := Nat.mul_le_mul_left (B^n) hm
  omega

theorem ones_succ {B : ℕ} (h : 1 < B) (n : ℕ) :
    ones B (n+1) = 1 + B * ones B n := by
  rw [add_comm,ones_cat h,show ones B 1 = 1 by
    rw [ones,pow_one,Nat.div_self (by omega)],pow_one]

def radix (w : ℕ) := 2^w

theorem radix_gt {w : ℕ} (hw : 0 < w) : 1 < radix w :=
  one_lt_pow₀ (by decide : (1:ℕ) < 2) hw.ne'

/-- The mask accepts any upper limit; powers of two give a full range. -/
def clip (w n b : ℕ) (z : ℤ) : ℤ :=
  let f := ones (radix w) n
  let t : ℤ := ↑(b*f)
  ↑((z+t).toNat &&& ((2*b-1)*f)) - t

theorem splice {w n : ℕ} (hw : 0 < w) (a z : ℕ) (ha : a < radix w) :
    z &&& (a*ones (radix w) (n+1)) =
      (z % radix w &&& a) + radix w * ((z / radix w) &&& (a*ones (radix w) n)) := by
  rw [ones_succ (radix_gt hw),mul_add,mul_one,mul_left_comm a (radix w)]
  unfold radix at ha
  have he (k : ℕ) : (z &&& (a+radix w*k)) % radix w = z % radix w &&& a := by
    rw [radix,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have hd (k : ℕ) : (z &&& (a+radix w*k)) / radix w = z / radix w &&& k := by
    rw [radix,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _
        (show 0 < 2^w by positivity),Nat.div_eq_of_lt ha,zero_add]
  rw [← he (a*ones (radix w) n),← hd (a*ones (radix w) n),Nat.mod_add_div]

/-- Grouping adjacent blocks gives exactly the nested mask. -/
theorem group {w n : ℕ} (hw : 0 < w) (hn : 0 < n) (m : ℕ) :
    ones (radix w) (n*m) = ones (radix w) n * ones (radix (w*n)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,add_comm,ones_cat (radix_gt hw),ih,
      ones_succ (radix_gt (Nat.mul_pos hw hn)),radix,radix,pow_mul]
    ring

theorem block_lt {B a : ℕ} (h : 1 < B) (ha : a < B) (n : ℕ) :
    a * ones B n < B^n := by
  have := mul_le_mul_left (show a ≤ B-1 by omega) (ones B n)
  rw [mul_comm (B-1),ones_mul h] at this
  have := Nat.one_le_pow n B (by omega)
  omega

end HawkingRadiation.Pack
