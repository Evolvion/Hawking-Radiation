import HawkingRadiation.ReferenceWaveAverage
import HawkingRadiation.HarmonicMoment

/-! # The finite response on the physical reference family

The remainder converges at every positive frequency and in the
Planck norm to the same explicit function of the harmonic moment.
The thermal calculation can also be expressed using the regularized
Binet integral at the physical temperature as regulator.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace ReferenceWave

def normalizedFinite (M k : ℝ) := closedPart muStar AStar bStar M k
def densityError (M τ k : ℝ) :=
  (exteriorSpectrum (reference τ) k - 1 - Spectrum.correction muStar AStar k*τ -
    spectralLog k*τ^2*log (1/τ) - normalizedFinite M k*τ^2)/τ^2

variable {M : ℝ} (hm : geometric muStar AStar bStar limitSpeed = joint muStar AStar M)
include hm

theorem error_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => densityError M τ k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh := (spectral_tendsto hk).sub_const (normalizedFinite M k)
  rw [spectralPart_of_joint hk hm,normalizedFinite,sub_self] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have ht : 0 < τ := hτ
  rw [spectralRemainder,quadraticPart,densityError,normalizedFinite]
  field_simp

theorem error_planck :
    Tendsto (fun τ => ∫ k in Ioi 0, |densityError M τ k| *weight k)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply reference_spectral_l1.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have ht : 0 < τ := hτ
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k hk
  dsimp only
  rw [← sub_mul,abs_mul,abs_of_pos (weight_pos hk),spectralPart_of_joint hk hm,
    spectralRemainder,quadraticPart,densityError,normalizedFinite]
  congr 2
  field_simp

theorem regularized :
    ScatteringExpansion (fun τ => luminosity (exteriorSpectrum (reference τ)))
      muStar AStar bStar 0 M := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨_,ht,?_⟩
  have hh := ((Finite.tendsto_thermalContributions muStar AStar bStar 0 M).comp ht).div_const 4
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh
  have hl := Tendsto.sub reference_spherical_expansion hh
  rw [finiteStar_of_joint hm,gammaStar,sub_self] at hl
  apply hl.congr'
  filter_upwards with τ
  rw [Function.comp_apply,quadraticPart,kappaStar,Finite.kappa,Finite.average_second,
    Finite.h,slope_eq_cost]
  change (luminosity (exteriorSpectrum (reference τ))-1-sigmaStar*τ)/τ^2-
    5/21*(Finite.bPlus muStar 0+Finite.bMinus AStar bStar)*log (1/τ)-_ =
    (luminosity (exteriorSpectrum (reference τ))-1-sigmaStar*τ)/τ^2 - _ - _
  ring

end ReferenceWave
end HawkingRadiation
