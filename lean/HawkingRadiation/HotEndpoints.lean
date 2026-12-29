import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exact checks of the four hot endpoints and a cubic chord estimate. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Real Set

def hotBound (τ y : ℝ) :=
  60*exp (-y)/(π^2*τ^2)*(y*(y^2/2 + 1.63 - π^2/τ) + y + 1)

/-- Clearing the positive thermal denominator leaves a concave cubic. -/
def surplus (y τ : ℝ) :=
  60*((y*(y^2/2+1.63)+y+1)*τ - y*π^2) - 1.1275*π^2*exp y*τ^3

lemma hotBound_gt {τ y : ℝ} (ht : 0 < τ) (hs : 0 < surplus y τ) :
    1.1275 < hotBound τ y := by
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ π^2*exp y*τ^3)
  have he : π^2*exp y*τ^3*hotBound τ y =
      60*((y*(y^2/2+1.63)+y+1)*τ - y*π^2) := by
    unfold hotBound
    rw [exp_neg]
    field_simp
    ring
  rw [he]
  unfold surplus at hs
  linarith

lemma surplus_between {a b y t : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Icc a b) (h₁ : 0 < surplus y a) (h₂ : 0 < surplus y b) :
    0 < surplus y t := by
  have he : (b-a)*surplus y t =
      (b-t)*surplus y a + (t-a)*surplus y b +
      1.1275*π^2*exp y*(b-a)*(t-a)*(b-t)*(a+b+t) := by
    unfold surplus
    ring
  have hta := sub_nonneg.mpr ht.1
  have hbt := sub_nonneg.mpr ht.2
  have hh := sub_pos.mpr hab
  have hpos : 0 < (b-t)*surplus y a + (t-a)*surplus y b := by
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using mul_pos hh h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hbt h₁.le)
        (mul_pos (sub_pos.mpr h) h₂)
  have hp := ha.trans ht.1
  have hb := ha.trans hab.le
  apply pos_of_mul_pos_right _ hh.le
  rw [he]
  exact add_pos_of_pos_of_nonneg hpos (by positivity)

lemma exp_six : exp 6 ≤ 403.429 := by
  rw [show (6:ℝ) = ↑(6:ℕ) by norm_num, ← exp_one_pow]
  exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le _).trans (by norm_num)

lemma exp_five_quarter : exp 5.25 ≤ 190.56627 := by
  have he : exp 5.25 ^ 4 = exp 1 ^ 21 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num)
  rw [he]
  exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le _).trans (by norm_num)

private lemma check_endpoint {y τ E : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ τ)
    (he : exp y ≤ E)
    (hc : 3.141592654^2*(60*y+1.1275*E*τ^3) <
      60*(y*(y^2/2+1.63)+y+1)*τ) : 0 < surplus y τ := by
  have hp : π^2 ≤ 3.141592654^2 :=
    pow_le_pow_left₀ pi_pos.le (pi_lt_d20.le.trans (by norm_num)) _
  have hx : 60*y+1.1275*exp y*τ^3 ≤ 60*y+1.1275*E*τ^3 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity))
  have hs := (mul_le_mul hp hx (by positivity) (by positivity)).trans_lt hc
  unfold surplus
  linarith

/-- All four endpoint checks use rational powers of the same upper bound for e. -/
theorem hot_endpoints :
    0 < surplus 6 0.65 ∧ 0 < surplus 6 0.82 ∧
    0 < surplus 5.25 0.82 ∧ 0 < surplus 5.25 1 := by
  refine ⟨check_endpoint (by norm_num) (by norm_num) exp_six (by norm_num),
    check_endpoint (by norm_num) (by norm_num) exp_six (by norm_num),
    check_endpoint (by norm_num) (by norm_num) exp_five_quarter (by norm_num),
    check_endpoint (by norm_num) (by norm_num) exp_five_quarter (by norm_num)⟩

theorem hotBound_uniform {τ : ℝ} (ht : τ ∈ Icc 0.65 1) :
    ∃ y : ℝ, 5 ≤ y ∧ 1.1275 < hotBound τ y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hot_endpoints
  have hp : 0 < τ := lt_of_lt_of_le (by norm_num) ht.1
  rcases le_total τ 0.82 with h | h
  · exact ⟨6, by norm_num, hotBound_gt hp
      (surplus_between (by norm_num) (by norm_num) ⟨ht.1,h⟩ h₁ h₂)⟩
  · exact ⟨5.25, by norm_num, hotBound_gt hp
      (surplus_between (by norm_num) (by norm_num) ⟨h,ht.2⟩ h₃ h₄)⟩

end HawkingRadiation.Uniform
