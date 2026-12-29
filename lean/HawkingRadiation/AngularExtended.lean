import HawkingRadiation.AngularPhase

/-! # The angular sum as a nonnegative extended integral

Divergent sums or integrals count as infinite power. On finite-power
exteriors the ordinary integral agrees with this definition. The small
reference family belongs to the finite-power class. -/

open Filter Set Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace HawkingRadiation.Angular

open HawkingRadiation.Uniform

def emission (e : Exterior) (n : ℕ) (k : ℝ) :=
  term (spectrum e) (horizonScale e*k) n * weight k

def combined (e : Exterior) (k : ℝ) :=
  higher (spectrum e) (horizonScale e*k) * weight k

def extendedExtra (e : Exterior) : ℝ≥0∞ :=
  ∫⁻ k in Ioi 0, ∑' n, ENNReal.ofReal (emission e n k)

def extendedPower (e : Exterior) : ℝ≥0∞ :=
  ENNReal.ofReal (luminosity (exteriorSpectrum e)) + extendedExtra e

variable {e : Exterior} {k : ℝ}

lemma emission_nonneg (e : Exterior) (n : ℕ) (hk : 0 < k) : 0 ≤ emission e n k :=
  mul_nonneg (term_nonneg _ (mul_pos (horizonScale_pos e) hk) _) (weight_pos hk).le

lemma emission_measurable (e : Exterior) (n : ℕ) : Measurable (emission e n) := by
  have hm := (spectrum e).measurable (n+1) (by omega)
  have hc : Measurable (fun k => horizonScale e*k) := by fun_prop
  have hp : Measurable weight := by unfold weight HawkingRadiation.Spectrum.p; fun_prop
  exact (measurable_const.mul ((hm.comp hc).div (by fun_prop))).mul hp

lemma combined_nonneg (e : Exterior) : 0 ≤ᵐ[volume.restrict (Ioi 0)] combined e := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact mul_nonneg (higher_nonneg _ (mul_pos (horizonScale_pos e) hk)) (weight_pos hk).le

lemma combined_measurable (e : Exterior) : Measurable (combined e) := by
  have hp : Measurable weight := by unfold weight HawkingRadiation.Spectrum.p; fun_prop
  exact ((higher_measurable _).comp (show Measurable (fun k => horizonScale e*k) by fun_prop)).mul hp

lemma emission_sum (e : Exterior) (k : ℝ) : ∑' n, emission e n k = combined e k := by
  unfold emission combined higher
  rw [tsum_mul_right]

theorem extended_series (e : Exterior) : extendedExtra e =
    ∑' n, ∫⁻ k in Ioi 0, ENNReal.ofReal (emission e n k) :=
  lintegral_tsum fun n => (emission_measurable e n).ennreal_ofReal.aemeasurable

theorem extended_ge (e : Exterior) :
    ENNReal.ofReal (luminosity (exteriorSpectrum e)) ≤ extendedPower e :=
  le_add_of_nonneg_right bot_le

lemma sphere_nonneg (e : Exterior) : 0 ≤ luminosity (exteriorSpectrum e) := by
  rw [luminosity_integral]
  refine setIntegral_nonneg measurableSet_Ioi ?_
  intro k hk
  have hh := ((exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk).1
  exact mul_nonneg (pos_of_mul_pos_right hh (by positivity)).le (weight_pos hk).le

theorem extended_eq_of_integrable (hs : ∀ k, 0 < k →
    Summable (term (spectrum e) (horizonScale e*k))) (hi : IntegrableOn (combined e) (Ioi 0)) :
    extendedPower e = ENNReal.ofReal (power e) := by
  have hp : 0 ≤ partialPower (spectrum e) e :=
    integral_nonneg_of_ae (combined_nonneg e)
  rw [extendedPower,power,totalP,ENNReal.ofReal_add (sphere_nonneg e) hp]
  congr 1
  change extendedExtra e = ENNReal.ofReal (∫ k in Ioi 0, combined e k)
  rw [ofReal_integral_eq_lintegral_ofReal hi (combined_nonneg e)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [← emission_sum]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => emission_nonneg _ n hk)
    ((hs k hk).mul_right _)).symm

theorem finite_eq (hf : extendedPower e ≠ ∞) :
    IntegrableOn (combined e) (Ioi 0) ∧ extendedPower e = ENNReal.ofReal (power e) := by
  have hv : extendedExtra e ≠ ∞ := fun he => hf (by simp [extendedPower,he])
  have hs : ∀ᵐ k ∂volume.restrict (Ioi 0), Summable (fun n => emission e n k) := by
    have hm : Measurable (fun k => ∑' n, ENNReal.ofReal (emission e n k)) :=
      Measurable.tsum fun n => (emission_measurable e n).ennreal_ofReal
    filter_upwards [ae_lt_top hm hv,ae_restrict_mem measurableSet_Ioi] with k hk hk'
    have hh := ENNReal.summable_toReal hk.ne
    simpa only [ENNReal.toReal_ofReal (emission_nonneg e _ hk')] using hh
  have he : extendedExtra e = ∫⁻ k in Ioi 0, ENNReal.ofReal (combined e k) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hs,ae_restrict_mem measurableSet_Ioi] with k hk hk'
    rw [← emission_sum]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun n => emission_nonneg _ n hk') hk).symm
  have hi : IntegrableOn (combined e) (Ioi 0) :=
    ⟨(combined_measurable e).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (combined_nonneg e)).mpr (by rw [← he]; exact lt_top_iff_ne_top.mpr hv)⟩
  have hp : 0 ≤ partialPower (spectrum e) e := integral_nonneg_of_ae (combined_nonneg e)
  refine ⟨hi,?_⟩
  rw [extendedPower,power,totalP,ENNReal.ofReal_add (sphere_nonneg e) hp,he,
    ← ofReal_integral_eq_lintegral_ofReal hi (combined_nonneg e)]
  rfl

theorem reference_extended : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    extendedPower (reference τ) = ENNReal.ofReal (power (reference τ)) :=
  reference_finite.mono fun _ h => extended_eq_of_integrable
    (fun _ hk => h.1 _ (mul_pos (horizonScale_pos _) hk)) h.2

end HawkingRadiation.Angular
