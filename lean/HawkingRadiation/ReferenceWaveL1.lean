import HawkingRadiation.ReferenceWaveSpectrum

/-! # Convergence in the Planck weighted L¹ norm

After the coefficients have been frozen, the finite residual is
dominated at every positive frequency by a temperature-independent
polynomial. This controls integration over moving frequency sets.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace ReferenceWave

def massBound := |-(muStar/(2*AStar))|+1
def shiftBound := |kappaStar bStar*log (4*π)/Spectrum.meanSquare|+1

def major (k : ℝ) :=
  control (AStar/2) k/(4*π)^2 +
    (π*k*massBound+2*π*k)/(4*π) + shiftBound*k^2

theorem tame_major : Tame major :=
  ((((tame_control _).div _).add
    (((((Tame.const π).mul Tame.var).mul (Tame.const _)).add
      ((Tame.const _).mul Tame.var)).div _))).add
        ((Tame.const _).mul (Tame.var.pow 2))

theorem spectral_control :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k, 0 < k → |spectralRemainder τ k| ≤ major k := by
  obtain ⟨δ,hd⟩ := profile
  have ht : Tendsto scale (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hu : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hh := hu.div_const (4*π)
    rw [zero_div] at hh
    exact hh.congr' (conversion.mono fun _ he => he.2.1.symm)
  filter_upwards [hd,ht.eventually_lt_const (half_pos AStar_pos),
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/12),decomposition δ,
    mass_rate.abs.eventually_lt_const (lt_add_one _),
    (shift_rate hd).abs.eventually_lt_const (lt_add_one _),
    inverse_rate.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)]
      with τ hτ ha ht' he hm hs hi
  obtain ⟨N,_,hw⟩ := hτ.problems (exteriorSpectrum_physical (reference τ))
  intro k hk
  obtain ⟨⟨w⟩,⟨v⟩⟩ := hw k hk
  have hu : |movingResponse δ τ k| ≤ control (AStar/2) k :=
    point_control hτ hk ha.le (by linarith) w v
  have hl : |Throat.loss k| ≤ 2*π*k := by
    rw [Throat.loss_eq hk,abs_of_pos (by have := Spectrum.b_pos hk; positivity)]
    linarith only [mul_lt_mul_of_pos_left (Spectrum.b_lt_half hk) pi_pos]
  rw [he k hk,major]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_div,abs_of_pos (by positivity : 0 < (4*π)^2)]
    exact div_le_div_of_nonneg_right hu (sq_nonneg _)
  · rw [abs_div,abs_of_pos (by positivity : 0 < 4*π)]
    refine div_le_div_of_nonneg_right ((abs_add_le ..).trans ?_) (by positivity)
    rw [abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_pos hk,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hm.le (by positivity))
      ((mul_le_of_le_one_right (abs_nonneg _) hi.le).trans hl)
  rw [abs_mul,abs_of_nonneg (sq_nonneg k)]
  exact mul_le_mul_of_nonneg_right hs.le (sq_nonneg _)

theorem integrable_remainder (τ : ℝ) :
    FinitePower (spectralRemainder τ) := by
  have hf := exteriorSpectrum_integrable (reference τ)
  have hw := weight_integrable
  have hk := weight_moment 2
  have hc : IntegrableOn (fun k => Spectrum.correction muStar AStar k * weight k) (Ioi 0) := by
    exact (((Spectrum.integrable_correction muStar AStar).const_mul 15).div_const
      (π^4)).congr (.of_forall fun _ => by unfold weight; ring)
  refine ((((Integrable.sub hf hw).sub (hc.const_mul τ)).div_const (τ^2)).sub
    (hk.const_mul (kappaStar bStar*log (1/τ)/Spectrum.meanSquare))).congr ?_
  filter_upwards with k
  dsimp only [Pi.sub_apply]
  unfold spectralRemainder quadraticPart spectralLog
  ring

theorem spectral_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => spectralRemainder τ k) (𝓝[>] (0:ℝ)) (𝓝 (spectralPart k)) :=
  reference_spectral_expansion hk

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

end ReferenceWave

open ReferenceWave

theorem reference_spectral_l1 :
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

end HawkingRadiation
