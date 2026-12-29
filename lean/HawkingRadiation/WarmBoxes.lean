import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Natural-number directed rounding for the nonnegative real update.
All bounds have the same fixed denominator. -/
namespace HawkingRadiation.Uniform.Warm

def S : ℕ := 10000000000000000000000000000000000000000

abbrev Box := ℕ × ℕ
noncomputable def val (a : ℕ) := (a:ℝ)/S

def Encl (A : Box) (x : ℝ) : Prop := val A.1 ≤ x ∧ x ≤ val A.2

def unit : Box := (S,S)
def plus (A B : Box) : Box := (A.1+B.1,A.2+B.2)
def minus (A B : Box) : Box := (A.1-B.2,A.2-B.1)
def ratio (A : Box) (u v : ℕ) : Box := (A.1*u/v,A.2*u/v+1)
def times (A B : Box) : Box := (A.1*B.1/S,A.2*B.2/S+1)
def recip (A : Box) : Box := (S^2/A.2,S^2/A.1+1)

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]

lemma val_nonneg (a : ℕ) : 0 ≤ val a := by unfold val; positivity

lemma val_add (a b : ℕ) : val (a+b) = val a+val b := by
  rw [val,val,val,Nat.cast_add,add_div]

lemma val_sub_le (a b : ℕ) : val a-val b ≤ val (a-b) := by
  rcases le_total b a with h|h
  · rw [val,val,val,Nat.cast_sub h,sub_div]
  · exact (sub_nonpos.mpr (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr h) (by positivity))).trans (val_nonneg _)

lemma val_sub_low {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : val a-val b ≤ x) :
    val (a-b) ≤ x := by
  rcases le_total b a with hl|hl
  · rwa [val,Nat.cast_sub hl,sub_div]
  · simpa only [Nat.sub_eq_zero_of_le hl,val,Nat.cast_zero,zero_div] using hx

lemma floor_lower (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma floor_upper (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ↑(a / b + 1) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans_eq (mul_comm _ _)

namespace Encl
variable {A B : Box} {x y : ℝ}

lemma nonneg (ha : Encl A x) : 0 ≤ x := (val_nonneg _).trans ha.1

theorem one : Encl unit 1 := by
  simp [Encl,unit,val,S_pos.ne']

theorem zero : Encl (0,0) 0 := by simp [Encl,val]

theorem add (ha : Encl A x) (hb : Encl B y) : Encl (plus A B) (x+y) := by
  simp only [Encl,plus,val_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem sub (ha : Encl A x) (hb : Encl B y) (hle : y ≤ x) :
    Encl (minus A B) (x-y) :=
  ⟨val_sub_low (sub_nonneg.mpr hle) (sub_le_sub ha.1 hb.2),
    (sub_le_sub ha.2 hb.1).trans (val_sub_le _ _)⟩

theorem scale (ha : Encl A x) (u : ℕ) {v : ℕ} (hv : 0 < v) :
    Encl (ratio A u v) (x*(u:ℝ)/v) := by
  simp only [Encl,ratio,val]
  constructor
  · refine (div_le_div_of_nonneg_right (floor_lower _ hv) S_pos.le).trans ?_
    rw [Nat.cast_mul,div_right_comm,mul_div_right_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha.1 (by positivity))
      (by positivity)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (floor_upper _ hv) S_pos.le)
    rw [Nat.cast_mul,div_right_comm _ (v:ℝ) S,mul_div_right_comm _ (u:ℝ) S]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha.2 (by positivity))
      (by positivity)

theorem mul (ha : Encl A x) (hb : Encl B y) : Encl (times A B) (x*y) := by
  have hs : 0 < S := by exact_mod_cast S_pos
  simp only [Encl,times,val]
  constructor
  · refine (div_le_div_of_nonneg_right (floor_lower _ hs) S_pos.le).trans ?_
    rw [Nat.cast_mul,mul_div_right_comm,mul_div_assoc]
    exact mul_le_mul ha.1 hb.1 (val_nonneg _) ha.nonneg
  · refine le_trans ?_ (div_le_div_of_nonneg_right (floor_upper _ hs) S_pos.le)
    rw [Nat.cast_mul,mul_div_right_comm _ (B.2:ℝ) S,mul_div_assoc (_ / (S:ℝ))]
    exact mul_le_mul ha.2 hb.2 hb.nonneg (val_nonneg _)

theorem inv (ha : Encl A x) (hl : 1 ≤ A.1) : Encl (recip A) x⁻¹ := by
  have hp : 0 < val A.1 := by
    have := S_pos
    have : 0 < A.1 := hl
    unfold val
    positivity
  have hq := hp.trans_le ha.1
  have hs := S_pos
  have hu : 0 < A.2 := by
    by_contra! h
    have hh := hq.trans_le ha.2
    rw [val,Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_div] at hh
    exact (lt_irrefl _ hh)
  have hl' : 0 < A.1 := hl
  simp only [Encl,recip,val]
  constructor
  · refine (div_le_div_of_nonneg_right (floor_lower _ hu) hs.le).trans ?_
    rw [Nat.cast_pow,show (S:ℝ)^2/A.2/S = (val A.2)⁻¹ by unfold val; field_simp]
    exact inv_anti₀ hq ha.2
  · refine le_trans ?_ (div_le_div_of_nonneg_right (floor_upper _ hl') hs.le)
    rw [Nat.cast_pow,show (S:ℝ)^2/A.1/S = (val A.1)⁻¹ by unfold val; field_simp]
    exact inv_anti₀ hp ha.1

end Encl
end HawkingRadiation.Uniform.Warm
