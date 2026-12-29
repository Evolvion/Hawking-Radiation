import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Topology
namespace HawkingRadiation.Finite

/-- Symmetrization of the real Binet correction. -/
noncomputable def binetKernel (a v ε : ℝ) : ℝ :=
  ((a ^ 2 + v ^ 2) * (a ^ 2 - v ^ 2) ^ 2 - ε ^ 2 * (a ^ 4 + v ^ 4)) /
    (((a - v) ^ 2 + ε ^ 2) * ((a + v) ^ 2 + ε ^ 2))

/-- The denominator has the same value after swapping the two variables. -/
lemma binet_denominator (a v ε : ℝ) :
    ((a - v)^2 + ε^2) * ((a + v)^2 + ε^2) =
      (v^2 + ε^2 - a^2)^2 + (2*ε*a)^2 := by ring

/-- Sharper than the factor two used for domination in the paper. -/
theorem abs_binetKernel_le (a v ε : ℝ) :
    |binetKernel a v ε| ≤ a^2 + v^2 := by
  let D := ((a - v)^2 + ε^2) * ((a + v)^2 + ε^2)
  have hd : 0 ≤ D := by unfold D; positivity
  unfold binetKernel
  rcases hd.eq_or_lt with h | h
  · unfold D at h
    rw [← h, div_zero, abs_zero]
    positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_le]
  unfold D
  constructor
  · have aux : 0 ≤ 2*(a^2+v^2)*(a^2-v^2)^2 +
        ε^2*(a^4+4*a^2*v^2+v^4) + (a^2+v^2)*ε^4 := by positivity
    linarith only [aux]
  · have aux : 0 ≤ ε^2*(3*a^4+4*a^2*v^2+3*v^4) +
        (a^2+v^2)*ε^4 := by positivity
    linarith only [aux]

theorem tendsto_binetKernel {a v : ℝ} (h : a^2 ≠ v^2) :
    Tendsto (binetKernel a v) (𝓝 0) (𝓝 (a^2 + v^2)) := by
  have hd : ((a-v)^2+(0:ℝ)^2)*((a+v)^2+(0:ℝ)^2) ≠ 0 := by
    rw [show ((a-v)^2+(0:ℝ)^2)*((a+v)^2+(0:ℝ)^2) = (a^2-v^2)^2 by ring]
    exact pow_ne_zero _ (sub_ne_zero.mpr h)
  have hc : ContinuousAt (binetKernel a v) 0 := by
    unfold binetKernel
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  have hz : binetKernel a v 0 = a^2 + v^2 := by
    unfold binetKernel
    rw [div_eq_iff hd]
    ring
  exact hz ▸ hc.tendsto

/-- The two real Binet terms after taking out the product measure. -/
theorem binet_symmetrize (a v ε : ℝ) :
    -(a^4*(v^2+ε^2-a^2)) / ((v^2+ε^2-a^2)^2 + (2*ε*a)^2)
    - v^4*(a^2+ε^2-v^2) / ((a^2+ε^2-v^2)^2 + (2*ε*v)^2) =
    binetKernel a v ε := by
  rw [← binet_denominator, ← binet_denominator v a,
    show (v-a)^2 = (a-v)^2 by ring, add_comm v a, ← sub_div]
  unfold binetKernel
  congr 1
  ring

variable (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ]

private theorem ae_sq_ne : ∀ᵐ p ∂ρ.prod ρ, p.1 ^ 2 ≠ p.2 ^ 2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 ≠ p.2 ^ 2} :=
    (measurableSet_eq_fun
      (show Measurable (fun p : ℝ × ℝ => p.1 ^ 2) by fun_prop)
      (show Measurable (fun p : ℝ × ℝ => p.2 ^ 2) by fun_prop)).compl
  apply (Measure.ae_prod_iff_ae_ae hm).2
  refine Eventually.of_forall fun x => ?_
  filter_upwards [ρ.ae_ne x, ρ.ae_ne (-x)] with y h h'
  exact fun e => (sq_eq_sq_iff_eq_or_eq_neg.mp e.symm).elim h h'

/-- The symmetrized correction converges for any finite atomless measure
with finite second moment. This uses the full neighbourhood of zero. -/
theorem tendsto_binet_integral (h₂ : Integrable (fun x : ℝ => x^2) ρ) :
    Tendsto (fun ε => ∫ p, binetKernel p.1 p.2 ε ∂ρ.prod ρ) (𝓝 0)
      (𝓝 (2 * ρ.real Set.univ * ∫ x, x^2 ∂ρ)) := by
  let W := fun p : ℝ × ℝ => p.1^2+p.2^2
  have he : (∫ p, W p ∂ρ.prod ρ) = 2 * ρ.real Set.univ * ∫ x, x^2 ∂ρ := by
    unfold W
    rw [integral_add (h₂.comp_fst ρ) (h₂.comp_snd ρ),
      integral_fun_fst (fun x : ℝ => x^2), integral_fun_snd (fun x : ℝ => x^2),
      smul_eq_mul]
    ring
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence W
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    unfold binetKernel
    fun_prop
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    exact abs_binetKernel_le p.1 p.2 ε
  · exact (h₂.comp_fst ρ).add (h₂.comp_snd ρ)
  · filter_upwards [ae_sq_ne ρ] with p hp
    exact tendsto_binetKernel hp

/-- For the Planck measure a n(a) da the mass is 1/24. -/
theorem tendsto_binet_correction (h₂ : Integrable (fun x : ℝ => x^2) ρ)
    (hm : ρ.real Set.univ = 1/24) (hn : (∫ x, x^2 ∂ρ) ≠ 0) :
    Tendsto (fun ε => (∫ p, binetKernel p.1 p.2 ε ∂ρ.prod ρ) / (∫ x, x^2 ∂ρ))
      (𝓝 0) (𝓝 (1/12 : ℝ)) := by
  have ht := (tendsto_binet_integral ρ h₂).div_const (∫ x, x^2 ∂ρ)
  rw [hm, mul_div_cancel_right₀ _ hn, show (2:ℝ)*(1/24) = 1/12 by norm_num] at ht
  exact ht

end HawkingRadiation.Finite
