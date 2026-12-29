import HawkingRadiation.DensityIntegral
import HawkingRadiation.FlightAverage
import HawkingRadiation.FlatIntegral

/-! # The Planck cosine deficit

The continuous quotient at zero has a direct sinc representation.
The frequency band [1,2] supplies a two-sided estimate at all times.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Transfer

def phase (s k : ℝ) := 2*sin (k*s)^2*weight k
def phaseMean (s : ℝ) := ∫ k in Ioi 0, phase s k
def phaseRatio (s : ℝ) := ∫ k in Ioi 0, 2*sinc (k*s)^2*(k^2*weight k)

theorem phase_formula (s : ℝ) :
    phaseMean s = ∫ k in Ioi 0, (1-cos (2*k*s))*weight k := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  dsimp only [phase]
  rw [mul_assoc 2 k s,cos_two_mul']
  exact congrArg (· * weight k) (by linarith [sin_sq_add_cos_sq (k*s)])

theorem phase_integrable (s : ℝ) : IntegrableOn (phase s) (Ioi 0) := by
  have hc : Continuous (fun k : ℝ => 2*sin (k*s)^2) := by fun_prop
  refine Integrable.mono' (weight_integrable.const_mul 2)
    (hc.aestronglyMeasurable.mul weight_integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hp := weight_pos hk
  unfold phase
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ hp.le
  nlinarith [sin_sq_add_cos_sq (k*s),sq_nonneg (cos (k*s))]

theorem phaseRatio_bound (s : ℝ) :
    ∀ᵐ k ∂volume.restrict (Ioi (0:ℝ)), ‖2*sinc (k*s)^2*(k^2*weight k)‖ ≤ 2*(k^2*weight k) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hp := weight_pos hk
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (k*s)) 2
  rw [sq_abs] at he
  rw [norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem phaseRatio_measurable (s : ℝ) :
    AEStronglyMeasurable (fun k => 2*sinc (k*s)^2*(k^2*weight k))
      (volume.restrict (Ioi 0)) := by
  have hc : Continuous (fun k : ℝ => 2*sinc (k*s)^2) :=
    continuous_const.mul ((continuous_sinc.comp (continuous_id.mul continuous_const)).pow 2)
  exact hc.aestronglyMeasurable.mul (weight_moment 2).aestronglyMeasurable

theorem phaseRatio_cont : Continuous phaseRatio := by
  refine continuous_of_dominated (F := fun s k => 2*sinc (k*s)^2*(k^2*weight k))
    phaseRatio_measurable phaseRatio_bound ((weight_moment 2).const_mul 2) ?_
  filter_upwards with k
  exact (continuous_const.mul
    ((continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)).mul continuous_const

theorem phaseRatio_zero : phaseRatio 0 = 2*Spectrum.meanSquare := by
  simp only [phaseRatio,mul_zero,sinc_zero,one_pow,mul_one,integral_const_mul,weight_second]

theorem phase_formula_ratio (s : ℝ) : phaseMean s = s^2*phaseRatio s := by
  rw [phaseRatio, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  dsimp only [phase]
  by_cases hk : k*s = 0
  · rw [hk,sin_zero]
    rcases mul_eq_zero.mp hk with h | h <;> simp [h]
  rw [sinc_of_ne_zero hk]
  obtain ⟨hk',hs⟩ := mul_ne_zero_iff.mp hk
  field_simp

theorem phase_kernel : Density.Kernel phaseMean (2 + 2*Spectrum.meanSquare) := by
  have hp := Spectrum.meanSquare_pos
  refine ⟨by positivity,?_,?_⟩
  · have hh : phaseMean = fun s => s^2*phaseRatio s := funext phase_formula_ratio
    exact hh ▸ ((continuous_id.pow 2).mul phaseRatio_cont).measurable
  intro s
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun _ hk =>
      mul_nonneg (by positivity) (weight_pos hk).le
  have h₁ : phaseMean s ≤ 2 := by
    have hu := integral_mono_ae (phase_integrable s) (weight_integrable.const_mul 2)
      (show phase s ≤ᵐ[volume.restrict (Ioi 0)] fun k => 2 * weight k from by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        unfold phase
        exact mul_le_mul_of_nonneg_right
          (by linarith [sin_sq_add_cos_sq (k*s),sq_nonneg (cos (k*s))]) (weight_pos hk).le)
    simpa only [phaseMean,integral_const_mul,weight_unit,mul_one] using hu
  have h₂ : phaseRatio s ≤ 2*Spectrum.meanSquare := by
    have hi := Integrable.mono' ((weight_moment 2).const_mul 2)
      (phaseRatio_measurable s) (phaseRatio_bound s)
    have hu := integral_mono_ae hi ((weight_moment 2).const_mul 2)
      ((phaseRatio_bound s).mono fun _ hh => (le_abs_self _).trans hh)
    simpa only [phaseRatio,integral_const_mul,weight_second] using hu
  unfold Density.weight
  rcases le_total 1 (s^2) with h | h
  · rw [min_eq_left h,mul_one]
    linarith
  rw [min_eq_right h,phase_formula_ratio]
  exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)).trans (by nlinarith [sq_nonneg s])

theorem phase_lower {s : ℝ} (hs : 0 ≤ s) :
    bandWeight/18 * Density.weight s ≤ phaseMean s := by
  have hi := phase_integrable s
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
  have h₁ := sin_average hs
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)] at h₁
  have hc : Continuous (fun k : ℝ => sin (k*s)^2) := by fun_prop
  have hj : IntegrableOn (fun k : ℝ => sin (k*s)^2) (Ioc 1 2) := (hc.integrableOn_Icc (a := 1) (b := 2)).mono_set Ioc_subset_Icc_self
  have h₂ : (∫ k in Ioc (1:ℝ) 2, (2*bandWeight)*sin (k*s)^2) ≤ phaseMean s := by
    refine (setIntegral_mono_on (hj.const_mul _) (hi.mono_set hsub)
      measurableSet_Ioc ?_).trans (setIntegral_mono_set hi ?_
        (Eventually.of_forall fun _ h => hsub h))
    · intro k hk
      unfold phase
      linarith only [mul_le_mul_of_nonneg_right (bandWeight_lower hk) (sq_nonneg (sin (k*s)))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact mul_nonneg (by positivity) (weight_pos hk).le
  rw [integral_const_mul] at h₂
  unfold Density.weight
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ bandWeight_pos.le]

end HawkingRadiation
