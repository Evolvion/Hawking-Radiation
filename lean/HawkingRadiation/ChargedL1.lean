import HawkingRadiation.ChargedSpectrum

/-! # Convergence of the charged residual in the Planck norm -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

open HawkingRadiation.Uniform

def shiftBound := |20/7/Spectrum.meanSquare*log (4*π)| + 1
def major (k : ℝ) := control k/(4*π)^2+k/4+shiftBound*k^2

theorem tame_major : Tame major :=
  (((tame_control.div _).add (Tame.var.div _))).add
        ((Tame.const _).mul (Tame.var.pow 2))

theorem spectral_control :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k, 0 < k → |spectralRemainder τ k| ≤ major k := by
  filter_upwards [moving_bound,small,shift_rate.abs.eventually_lt_const
    (lt_add_one _)] with τ hu ht hs k hk
  rw [decomposition ht.1.1 hk,major]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_div,abs_of_pos (by positivity : 0 < (4*π)^2)]
    exact div_le_div_of_nonneg_right (hu k hk) (sq_nonneg _)
  · exact (abs_of_pos (by positivity : 0 < k/4)).le
  rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
  exact mul_le_mul_of_nonneg_right hs.le (sq_nonneg _)

theorem integrable_remainder (τ : ℝ) :
    FinitePower (spectralRemainder τ) := by
  have hf := exteriorSpectrum_integrable (exterior τ)
  have hw := weight_integrable
  have hk := weight_moment 2
  have hc : IntegrableOn (fun k => Spectrum.correction 2 1 k * weight k) (Ioi 0) := by
    exact (((Spectrum.integrable_correction 2 1).const_mul 15).div_const
      (π^4)).congr (.of_forall fun _ => by unfold weight; ring)
  refine ((((Integrable.sub hf hw).sub (hc.const_mul τ)).div_const (τ^2)).sub
    (hk.const_mul (20/7*log (1/τ)/Spectrum.meanSquare))).congr ?_
  filter_upwards with k
  dsimp only [Pi.sub_apply]
  unfold spectralRemainder quadraticPart spectralLog
  ring

theorem major_limit (k : ℝ) (hk : 0 < k) : |spectralPart k| ≤ major k :=
  le_of_tendsto (Tendsto.abs (spectral_tendsto hk))
    (spectral_control.mono fun _ h => h k hk)

theorem spectral_integrable : FinitePower spectralPart := by
  obtain ⟨τ,hτ⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have hh : ∀ᵐ k ∂volume.restrict (Ioi 0), Tendsto
      (fun n => spectralRemainder (τ n) k*weight k) atTop (𝓝 (spectralPart k*weight k)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun k hk =>
      ((Tendsto.comp (spectral_tendsto hk) hτ).mul_const _)
  refine Integrable.mono' tame_major.integrable
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (integrable_remainder (τ n)).aestronglyMeasurable) hh) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk)]
  exact mul_le_mul_of_nonneg_right (major_limit k hk) (weight_pos hk).le

theorem spectral_l1 :
    Tendsto (fun τ => ∫ k in Ioi (0:ℝ),
      |spectralRemainder τ k*weight k-spectralPart k*weight k|)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioi (0:ℝ))) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun τ => (Integrable.sub (integrable_remainder τ)
      spectral_integrable).abs.aestronglyMeasurable) ?_ (tame_major.integrable.const_mul 2) ?_
  · filter_upwards [spectral_control] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs,abs_abs]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (weight_pos hk)]
    linarith only [mul_le_mul_of_nonneg_right (hτ k hk) (weight_pos hk).le,
      mul_le_mul_of_nonneg_right (major_limit k hk) (weight_pos hk).le]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hh := (((spectral_tendsto hk).mul_const
    (weight k)).sub_const (spectralPart k*weight k)).abs
  rwa [sub_self,abs_zero] at hh

end HawkingRadiation.Charged
