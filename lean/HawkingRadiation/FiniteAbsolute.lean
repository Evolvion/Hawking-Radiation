import HawkingRadiation.FiniteRiccati
import Mathlib.Analysis.PSeries

noncomputable section
namespace HawkingRadiation.Finite
open Filter Finset Real
open scoped Topology

/-- Majorant justifying termwise integration of the squared profile. -/
theorem riccati_majorant :
    Summable (fun p : ℕ × ℕ =>
      1 / (((p.1:ℝ)+1)*((p.2:ℝ)+1)*((p.1:ℝ)+1+((p.2:ℝ)+1)))) := by
  let f (n : ℕ) := 1/(((n:ℝ)+1) * √((n:ℝ)+1))
  have hs : Summable f := by
    have hh := (summable_nat_add_iff 1).2
      (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/2))
    refine hh.congr (fun n => ?_)
    unfold f
    rw [Nat.cast_add_one, rpow_add (by positivity), rpow_one, sqrt_eq_rpow]
  have hb (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      1/(x*y*(x+y)) ≤ 1/(x*√x) * (1/(y*√y)) := by
    have hh : √x*√y ≤ x+y := by
      nlinarith [sq_sqrt hx.le, sq_sqrt hy.le, sq_nonneg (√x-√y)]
    field_simp
    linarith
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun p => hb _ _ (by positivity) (by positivity)) (summable_mul_of_summable_norm hs.norm hs.norm)

def riccatiCell (z : ℂ) (p : ℕ × ℕ) :=
  z/(shifted z p.1 * shifted z p.2 * shifted z (p.1 + p.2 + 1))

theorem summable_riccatiCell {z : ℂ} (hz : z.re = 0) :
    Summable (riccatiCell z) := by
  refine Summable.of_norm_bounded (riccati_majorant.mul_left ‖z‖) ?_
  intro p
  unfold riccatiCell
  rw [norm_div, norm_mul, norm_mul, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  have he := shifted_lb hz (p.1 + p.2 + 1)
  push_cast at he
  rw [show (p.1:ℝ)+p.2+1+1 = (p.1:ℝ)+1+((p.2:ℝ)+1) by ring] at he
  exact mul_le_mul (mul_le_mul (shifted_lb hz p.1) (shifted_lb hz p.2)
    (by positivity) (by positivity)) he (by positivity) (by positivity)

private lemma diagonal (z : ℂ) (j : ℕ) :
    (∑' u : ↥(antidiagonal j), riccatiCell z u.val) =
      ∑ i ∈ range (j+1), z/(shifted z i * shifted z (j+1-1-i) * shifted z (j+1)) := by
  rw [Finset.tsum_subtype, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have hh := mem_range.mp hi
  simp only [riccatiCell, Nat.add_sub_cancel, show i+(j-i)+1 = j+1 by omega]

lemma tendsto_riccati_series {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun n => riccatiSum z (n+1)) atTop (𝓝 (∑' p, riccatiCell z p)) := by
  let e := HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hs := e.summable_iff.mpr (summable_riccatiCell hz)
  erw [← e.tsum_eq (riccatiCell z), hs.tsum_sigma]
  refine hs.sigma.hasSum.tendsto_sum_nat.congr' ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only [riccatiSum]
  rw [sum_range_succ']
  simp only [range_zero, sum_empty, add_zero]
  apply sum_congr rfl
  exact fun j _ => diagonal z j

/-- The absolutely convergent inner double sum, exactly as it enters the
quadratic correction, evaluated without a Riemann sum at a singular corner. -/
theorem riccati_double_sum {a : ℝ} (ha : 0 < a) :
    (∑' p, riccatiCell (-(a*Complex.I)) p).re/2 = riccatiLimit a := by
  have hs := (Complex.continuous_re.tendsto _).comp
    (tendsto_riccati_series (z := -(a*Complex.I)) (by simp))
  exact tendsto_nhds_unique (hs.div_const 2) ((riccati_inner ha).comp (tendsto_add_atTop_nat 1))

end HawkingRadiation.Finite
