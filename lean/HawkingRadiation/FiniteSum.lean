import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The truncated quadratic Riccati sum, and its complementary triangle. -/
noncomputable section
namespace HawkingRadiation.Finite

open Finset Filter Complex
open scoped Topology Real

/-- Zero-based indices. The positive integer pair is (i+1, j+1). -/
def corner {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → ℕ → E) :=
  ∑ i ∈ range N, ∑ j ∈ Ico (N-1-i) N, f i j

private lemma corner_as_square {E : Type*} [AddCommMonoid E] (N : ℕ)
    (f : ℕ → ℕ → E) :
    corner N f = ∑ i ∈ range N, ∑ j ∈ range N, if N ≤ i+j+1 then f i j else 0 := by
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_Ico, mem_filter, mem_range]
  omega

lemma corner_swap {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → ℕ → E) :
    corner N f = corner N (fun i j => f j i) := by
  rw [corner_as_square, corner_as_square, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_comm i j]

private lemma corner_step (N : ℕ) (u : ℕ → ℂ) :
    corner (N+1) (fun i j => u i*u j) =
      corner N (fun i j => u i*u j) - (∑ i ∈ range N, u i*u (N-1-i))
        + 2*u N*(∑ i ∈ range N, u i) + (u N)^2 := by
  have hr : ∀ i ∈ range N, (∑ j ∈ Ico (N-i) (N+1), u i*u j) =
      (∑ j ∈ Ico (N-1-i) N, u i*u j) - u i*u (N-1-i) + u i*u N := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [sum_Ico_succ_top (Nat.sub_le N i), sum_eq_sum_Ico_succ_bot
      (show N-1-i < N by omega), show N-1-i+1 = N-i by omega]
    ring
  unfold corner
  simp only [Nat.add_sub_cancel]
  rw [sum_range_succ, sum_congr rfl hr, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, Nat.sub_self, Nat.Ico_zero_eq_range, ← mul_sum, sum_range_succ]
  ring

def shifted (z : ℂ) (i : ℕ) := (i:ℂ)+1+z

/-- Triangular truncation at m+n ≤ N, with m=i+1 and m+n=j+1. -/
def riccatiSum (z : ℂ) (N : ℕ) :=
  ∑ j ∈ range N, ∑ i ∈ range j,
    z / (shifted z i * shifted z (j-1-i) * shifted z j)

lemma shifted_lb {z : ℂ} (hz : z.re = 0) (i : ℕ) :
    (i:ℝ) + 1 ≤ ‖shifted z i‖ := by
  have h := abs_re_le_norm (shifted z i)
  simpa [shifted, hz, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ) + 1)] using h

private lemma shifted_ne {z : ℂ} (hz : z.re = 0) (i : ℕ) : shifted z i ≠ 0 :=
  norm_pos_iff.mp ((by positivity : (0:ℝ) < i+1).trans_le (shifted_lb hz i))

private lemma cell_identity {z : ℂ} (hz : z.re = 0) {i j : ℕ} (h : i < j) :
    z / (shifted z i * shifted z (j-1-i) * shifted z j) =
    (shifted z j)⁻¹ * ((shifted z i)⁻¹ + (shifted z (j-1-i))⁻¹)
    - (shifted z i)⁻¹ * (shifted z (j-1-i))⁻¹ := by
  field_simp [shifted_ne hz]
  unfold shifted
  rw [Nat.cast_sub (by omega : i ≤ j-1), Nat.cast_sub (by omega : 1 ≤ j)]
  push_cast
  ring

/-- Exact cancellation in the complex finite sum. -/
theorem riccati_sum_identity {z : ℂ} (hz : z.re = 0) (N : ℕ) :
    riccatiSum z N = corner N (fun i j => (shifted z i)⁻¹ * (shifted z j)⁻¹)
      - ∑ j ∈ range N, ((shifted z j)⁻¹)^2 := by
  induction N with
  | zero => simp [riccatiSum, corner]
  | succ N ih =>
    have hr := sum_congr (s₁ := range N) rfl
      (fun i hi => cell_identity hz (mem_range.mp hi))
    unfold riccatiSum at *
    rw [sum_range_succ, ih, hr, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      sum_range_reflect (fun j => (shifted z j)⁻¹) N,
      corner_step N (fun i => (shifted z i)⁻¹), sum_range_succ]
    ring

private lemma shifted_inv_le {z : ℂ} (hz : z.re = 0) (i : ℕ) :
    ‖(shifted z i)⁻¹‖ ≤ ((i:ℝ)+1)⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ (by positivity) (shifted_lb hz i)

private lemma inv_difference {z : ℂ} (hz : z.re = 0) (i : ℕ) :
    ‖(shifted z i)⁻¹ - (shifted 0 i)⁻¹‖ ≤ ‖z‖*((i:ℝ)+1)⁻¹^2 := by
  have he : (shifted z i)⁻¹ - (shifted 0 i)⁻¹ =
      -z*(shifted z i)⁻¹*(shifted 0 i)⁻¹ := by
    field_simp [shifted_ne hz, shifted_ne (z := 0) rfl]
    unfold shifted
    ring
  rw [he, norm_mul, norm_mul, norm_neg, sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (shifted_inv_le hz i) (norm_nonneg _))
    (shifted_inv_le (z := 0) rfl i) (norm_nonneg _) (by positivity)

private lemma corner_real_bound {x y N : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hn : 0 < N) (hs : N ≤ x+y) :
    x⁻¹^2*y⁻¹ + x⁻¹*y⁻¹^2 ≤ 2*N⁻¹*(x⁻¹^2+y⁻¹^2) := by
  field_simp
  nlinarith [sq_nonneg (x-y), mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x+y)]

private lemma corner_cell_difference {z : ℂ} (hz : z.re = 0) {N i j : ℕ} (hN : 0 < N)
    (hj : N-1-i ≤ j) :
    ‖(shifted z i)⁻¹ * (shifted z j)⁻¹ - (shifted 0 i)⁻¹ * (shifted 0 j)⁻¹‖ ≤
      2*‖z‖*(N:ℝ)⁻¹*(((i:ℝ)+1)⁻¹^2 + ((j:ℝ)+1)⁻¹^2) := by
  have hs : (N:ℝ) ≤ ((i:ℝ)+1) + ((j:ℝ)+1) := by exact_mod_cast (by omega : N ≤ i+1+(j+1))
  rw [show (shifted z i)⁻¹ * (shifted z j)⁻¹ - (shifted 0 i)⁻¹ * (shifted 0 j)⁻¹ =
       ((shifted z i)⁻¹ - (shifted 0 i)⁻¹) * (shifted z j)⁻¹ +
       (shifted 0 i)⁻¹ * ((shifted z j)⁻¹ - (shifted 0 j)⁻¹) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hi := mul_le_mul (inv_difference hz i) (shifted_inv_le hz j)
    (norm_nonneg _) (by positivity)
  have hk := mul_le_mul (shifted_inv_le (z := 0) rfl i)
    (inv_difference hz j) (norm_nonneg _) (by positivity)
  refine (add_le_add hi hk).trans ?_
  have hb := mul_le_mul_of_nonneg_left (corner_real_bound (by positivity)
    (by positivity) (by positivity) hs) (norm_nonneg z)
  linarith only [hb]

private lemma corner_weight (N : ℕ) :
    corner N (fun i j => ((i:ℝ)+1)⁻¹^2 + ((j:ℝ)+1)⁻¹^2) =
      2*∑ i ∈ range N, 1/((i:ℝ)+1) := by
  have h₁ : corner N (fun i _ => ((i:ℝ)+1)⁻¹^2) =
      ∑ i ∈ range N, 1/((i:ℝ)+1) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show N-(N-1-i)=i+1 by omega]
    push_cast
    field_simp
  have h₂ := corner_swap N (fun i _ => ((i:ℝ)+1)⁻¹^2)
  rw [two_mul, ← h₁]
  conv_rhs => rhs; rw [h₂]
  simp only [corner, sum_add_distrib]

/-- Difference from zero shift is O(log N / N). -/
theorem corner_difference {z : ℂ} (hz : z.re = 0) (N : ℕ) :
    ‖corner N (fun i j => (shifted z i)⁻¹*(shifted z j)⁻¹) -
     corner N (fun i j => (shifted 0 i)⁻¹*(shifted 0 j)⁻¹)‖ ≤
     4*‖z‖*((N:ℝ)⁻¹ * ∑ i ∈ range N, 1/((i:ℝ)+1)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp [corner]
  rw [show 4*‖z‖*((N:ℝ)⁻¹ * ∑ i ∈ range N, 1/((i:ℝ)+1)) =
      2*‖z‖*(N:ℝ)⁻¹*(2*∑ i ∈ range N, 1/((i:ℝ)+1)) by ring, ← corner_weight]
  unfold corner
  rw [← sum_sub_distrib, mul_sum]
  apply norm_sum_le_of_le
  intro i _
  rw [← sum_sub_distrib, mul_sum]
  exact norm_sum_le_of_le _ (fun j hj => corner_cell_difference hz hn (mem_Ico.mp hj).1)


private lemma basel_shift :
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two

private lemma tendsto_zero_shift :
    Tendsto (fun N => corner N (fun i j => (shifted 0 i)⁻¹*(shifted 0 j)⁻¹))
      atTop (𝓝 ((π:ℂ)^2/6)) := by
  have hs : HasSum (fun n => ((shifted 0 n)⁻¹)^2) ((π:ℂ)^2/6) := by
    simpa [shifted, one_div, inv_pow] using Complex.hasSum_ofReal.mpr basel_shift
  refine hs.tendsto_sum_nat.congr' (Eventually.of_forall fun N => ?_)
  have he := riccati_sum_identity (z := 0) rfl N
  simp only [riccatiSum, zero_div, sum_const_zero] at he
  exact (sub_eq_zero.mp he.symm).symm

/-- The complementary triangle tends to ζ(2) even for arbitrary fixed
imaginary shift. This bypasses the integral comparison near both corners. -/
theorem tendsto_corner {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun N => corner N (fun i j => (shifted z i)⁻¹*(shifted z j)⁻¹))
      atTop (𝓝 ((π:ℂ)^2/6)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro.const_mul (4*‖z‖)
  rw [mul_zero] at h
  have hd := squeeze_zero_norm (corner_difference hz) h
  simpa only [sub_add_cancel, zero_add] using hd.add tendsto_zero_shift

lemma shifted_squares_summable {z : ℂ} (hz : z.re = 0) :
    Summable (fun n => ((shifted z n)⁻¹)^2) := by
  refine Summable.of_norm_bounded basel_shift.summable (fun n => ?_)
  rw [norm_pow, one_div, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (shifted_inv_le hz n) _

/-- Exact limiting quadratic sum before the partial fraction evaluation. -/
theorem tendsto_riccatiSum {z : ℂ} (hz : z.re = 0) :
    Tendsto (riccatiSum z) atTop
      (𝓝 ((π:ℂ)^2/6 - ∑' n, ((shifted z n)⁻¹)^2)) := by
  have hs := (shifted_squares_summable hz).hasSum.tendsto_sum_nat
  exact ((tendsto_corner hz).sub hs).congr' (Eventually.of_forall fun N =>
    (riccati_sum_identity hz N).symm)

end HawkingRadiation.Finite
