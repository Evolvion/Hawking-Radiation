import HawkingRadiation.PackRate

/-! # Fixed point approximations to affine polynomial coefficients -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set

def fixed (x : ℚ) : ℤ := ⌊(unit : ℚ)*x⌋

theorem fixed_err (x : ℚ) : |(fixed x : ℝ) - (unit:ℝ)*(x:ℝ)| ≤ 1 := by
  have ha := Int.floor_le ((unit:ℚ)*x)
  have hb := Int.lt_floor_add_one ((unit:ℚ)*x)
  change (fixed x:ℚ) ≤ _ at ha
  change _ < (fixed x:ℚ)+1 at hb
  have hc : (fixed x:ℝ) ≤ (unit:ℝ)*(x:ℝ) := by exact_mod_cast ha
  have hd : (unit:ℝ)*(x:ℝ) < (fixed x:ℝ)+1 := by exact_mod_cast hb
  rw [abs_le]
  constructor <;> linarith

namespace Scalar

abbrev Series := List (ℚ × ℚ)

def coefficients (p : Series) : List (ℤ × ℤ) := p.map fun u => (fixed u.1,fixed u.2)

def val (x y : ℝ) : Series → ℝ
  | [] => 0
  | (a,b)::t => (a + x*b) + y*val x y t

variable {x y : ℝ} {a b : ℚ} {p : Series}

theorem eval_error (hx : |x| ≤ 1) (hy : |y| ≤ 1) (p : Series) :
    |rateEval x y (coefficients p) - (unit:ℝ)*val x y p| ≤ 2*p.length := by
  induction p with
  | nil => simp [rateEval,coefficients,val]
  | cons u p ih =>
    obtain ⟨a,b⟩ := u
    change |((fixed a:ℝ) + x*(fixed b:ℝ)) + y*rateEval x y (coefficients p) -
      (unit:ℝ)*(((a:ℝ)+x*b) + y*val x y p)| ≤ 2*((p.length+1:ℕ):ℝ)
    rw [show (fixed a:ℝ) + x*(fixed b:ℝ) + y*rateEval x y (coefficients p) -
      (unit:ℝ)*(((a:ℝ)+x*b) + y*val x y p) =
      ((fixed a:ℝ)-(unit:ℝ)*a) + x*((fixed b:ℝ)-(unit:ℝ)*b) +
      y*(rateEval x y (coefficients p) - (unit:ℝ)*val x y p) by ring]
    refine (abs_add_le ..).trans ?_
    apply le_trans (add_le_add (abs_add_le ..) le_rfl)
    rw [abs_mul,abs_mul]
    apply le_trans (add_le_add (add_le_add (fixed_err a)
      (mul_le_mul hx (fixed_err b) (abs_nonneg _) zero_le_one))
      (mul_le_mul hy ih (abs_nonneg _) zero_le_one))
    push_cast
    linarith

def E : ℝ := 1/10^30

theorem rep (hp : rateFit (coefficients p)) (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ r : Bi, Grid r 2 96 limit ∧ stamp base (n+1) r = rateCode n (coefficients p) ∧
      ∀ y ∈ Icc (0:ℝ) 1, |value x y r / unit - val x y p| ≤ E := by
  obtain ⟨r,h,e,w⟩ := rateCode_rep hp n
  refine ⟨r,h,e,fun y hy => ?_⟩
  have hl : p.length ≤ 96 := by
    simpa only [coefficients,List.length_map,decide_eq_true_eq] using (Bool.and_eq_true_iff.mp hp).1
  have hz : (p.length:ℝ) ≤ 96 := by exact_mod_cast hl
  rw [w,div_sub' unit_pos.ne',abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  exact (eval_error hx (by rw [abs_of_nonneg hy.1]; exact hy.2) p).trans
    ((mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [E,unit]))

theorem ratio {a b c d t : ℝ} (ha : |a/unit-c| ≤ E) (hb : |b/unit-d| ≤ E)
    (hc : 1/4 ≤ c) (hd : d = c*t) (ht : |t| ≤ 14) :
    (unit:ℝ)/16 ≤ a ∧ |b/a-t| ≤ 1/10^27 := by
  have ha' := (abs_le.mp ha).1
  have hu : 1/8 ≤ a/unit := by unfold E at ha'; linarith
  have huv := unit_pos
  have hap : 0 < a := by
    have := (le_div_iff₀ huv).mp hu
    linarith
  refine ⟨by linarith [(le_div_iff₀ huv).mp hu],?_⟩
  have h₁ := (abs_sub (b/unit-d) ((a/unit-c)*t)).trans (add_le_add hb
    (by rw [abs_mul]; exact mul_le_mul ha ht (abs_nonneg _) (by norm_num [E]) :
      |(a/unit-c)*t| ≤ E*14))
  have h₂ : b/a-t = ((b/unit-d) - (a/unit-c)*t)/(a/unit) := by
    rw [hd]
    field_simp
    ring
  rw [h₂,abs_div,abs_of_pos (div_pos hap huv),div_le_iff₀ (div_pos hap huv)]
  refine h₁.trans ?_
  unfold E
  linarith only [hu]

end Scalar

end HawkingRadiation.Pack
