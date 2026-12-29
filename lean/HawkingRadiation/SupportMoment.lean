import HawkingRadiation.SupportSlope
import Mathlib.Analysis.PSeries

/-! # A rational enclosure of the moment in the slope equation

The series for ζ(5) includes the index zero, whose Lean summand is zero.
Fourteen nonzero terms and a telescoping upper bound suffice.
-/

noncomputable section

open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Support

def zetaFive : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^5

/-- The coefficient C in its series representation. -/
def seriesMoment : ℝ := 360 * zetaFive / π^3

private theorem next_term {x : ℝ} (hx : 0 < x) :
    1/(x+1)^5 + 1/(4*(x+1)^4) ≤ 1/(4*x^4) := by
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem zetaFive_bounds :
    103692/100000 ≤ zetaFive ∧ zetaFive ≤ 103693/100000 := by
  let f : ℕ → ℝ := fun n => 1 / (n:ℝ)^5
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hlo : (103692:ℝ)/100000 ≤ ∑ n ∈ Finset.range 15, f n := by
    norm_num [Finset.sum_range_succ, f]
  have hhi : ∀ n : ℕ, (∑ i ∈ Finset.range (n+15), f i) +
      1/(4*((n:ℝ)+14)^4) ≤ 103693/100000 := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_succ, f]
    | succ n ih =>
      rw [show n.succ + 15 = (n+15)+1 by omega, Finset.sum_range_succ]
      have ht : f (n+15) + 1/(4*((n.succ:ℝ)+14)^4) ≤ 1/(4*((n:ℝ)+14)^4) := by
        have h := next_term (show 0 < (n:ℝ)+14 by positivity)
        unfold f
        push_cast
        convert h using 1
        ring
      linarith only [ht, ih]
  refine ⟨hlo.trans (hs.sum_le_tsum _ (fun n _ => by unfold f; positivity)), ?_⟩
  apply le_of_tendsto' (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 15))
  intro n
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hhi n)

theorem seriesMoment_bounds :
    120392/10000 < seriesMoment ∧ seriesMoment < 120394/10000 := by
  unfold seriesMoment
  constructor
  · apply (lt_div_iff₀ (pow_pos pi_pos 3)).mpr
    linarith only [zetaFive_bounds.1, pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 3]
  · apply (div_lt_iff₀ (pow_pos pi_pos 3)).mpr
    linarith only [zetaFive_bounds.2,
      pow_le_pow_left₀ (show (0:ℝ) ≤ 3.141592 by norm_num) pi_gt_d6.le 3]

/-- Existence and uniqueness with no assumed numerical bounds. -/
theorem slope_series_existsUnique :
    ∃! l : ℝ, l ∈ Icc (59/100 : ℝ) (63/100) ∧
      2*l*seriesMoment * exp (-K l (1/4) - (1+l)*G l (1/4)) = 12*π - 2*seriesMoment :=
  slope_existsUnique seriesMoment_bounds.1 seriesMoment_bounds.2

end HawkingRadiation.Support
