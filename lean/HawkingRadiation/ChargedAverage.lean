import HawkingRadiation.ChargedClosed

/-! # Exact Planck average of the charged finite coefficient -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

open HawkingRadiation.Uniform

theorem charge_mean : (∫ k in Ioi 0, chargePart (k/(2*π))*weight k) =
    2/3*(Finite.h-Finite.dZero) := by
  have he := integral_comp_mul_left_Ioi'
    (fun k => chargePart (k/(2*π))*weight k) 0 (by positivity : 0 < 2*π)
  have hs (a : ℝ) : chargePart (2*π*a/(2*π))*weight (2*π*a) =
      (160/(2*π))*(a^5*Finite.occupation a-a^5*Finite.occupation a*(log a+eulerMascheroniConstant)) := by
    rw [mul_div_cancel_left₀ a (by positivity)]
    unfold chargePart weight Spectrum.p Finite.occupation
    field_simp
    ring
  have hi : IntegrableOn (fun a => a^5*Finite.occupation a) (Ioi 0) := by
    by_contra hn
    have hu := Finite.planck_fifth
    rw [integral_undef hn] at hu
    norm_num at hu
  have hj : IntegrableOn (fun a => a^5*Finite.occupation a*(log a+eulerMascheroniConstant))
      (Ioi 0) := by
    simp_rw [mul_add (_ * Finite.occupation _) (log _)]
    exact Finite.planck_log_integrable.add (hi.mul_const _)
  simp_rw [hs,mul_zero,smul_eq_mul,integral_const_mul,integral_sub hi hj] at he
  rw [← he,Finite.h,← Finite.planck_second_normalized,← Finite.logMoment,Finite.planck_third]
  field_simp
  ring

theorem spectral_mean :
    luminosity spectralPart = Finite.gamma 2 1 0 1 9 Finite.meanA Finite.dZero := by
  have hi : FinitePower (closedPart 2 1 0 9) := by
    have hj : IntegrableOn (fun k => k*weight k) (Ioi 0) := by simpa using weight_moment 1
    refine (((Finite.planck_response_integrable 2 1 0 9).div_const 4).sub
      (hj.const_mul (2/(8*1)))).congr ?_
    filter_upwards with k
    simp only [Pi.sub_apply,closedPart]
    ring
  have hh : luminosity (closedPart 2 1 0 9) - luminosity spectralPart =
      2/3*(Finite.h-Finite.dZero) := by
    rw [luminosity_integral,luminosity_integral,← integral_sub hi spectral_integrable,← charge_mean]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk
    dsimp only
    rw [spectralPart_eq hk]
    ring
  rw [mean_closedPart] at hh
  unfold Finite.gamma Finite.bPlus at hh ⊢
  linarith only [hh]

theorem mean_remainder (τ : ℝ) :
    luminosity (spectralRemainder τ) = quadraticPart power 3 (20/7) τ := by
  have hf := exteriorSpectrum_integrable (exterior τ)
  have hw := weight_integrable
  have hk := weight_moment 2
  have hc : IntegrableOn (fun k => Spectrum.correction 2 1 k * weight k) (Ioi 0) := by
    exact (((Spectrum.integrable_correction 2 1).const_mul 15).div_const
      (π^4)).congr (.of_forall fun _ => by unfold weight; ring)
  have hs : (∫ k in Ioi 0, Spectrum.correction 2 1 k * weight k) = 3 := by
    unfold weight
    rw [integrated_slope,← slope_eq_cost,slope_eq_sigma,Finite.sigma_RN]
  let c := 20/7*log (1/τ)/Spectrum.meanSquare
  have he (k : ℝ) : spectralRemainder τ k*weight k =
      ((exteriorSpectrum (exterior τ) k*weight k-weight k)-τ*(Spectrum.correction 2 1 k*weight k))/τ^2 -
      c*(k^2*weight k) := by
    unfold spectralRemainder quadraticPart spectralLog c
    ring
  rw [luminosity_integral]
  simp_rw [he]
  erw [integral_sub (((Integrable.sub hf hw).sub (hc.const_mul τ)).div_const (τ^2))
    (hk.const_mul c),integral_div,integral_sub (Integrable.sub hf hw) (hc.const_mul τ),
    integral_sub hf hw,integral_const_mul,integral_const_mul,weight_unit,hs,weight_second]
  rw [quadraticPart,power,spectrum,luminosity_integral]
  unfold c
  rw [div_mul_cancel₀ _ Spectrum.meanSquare_pos.ne']
  ring

theorem power_limit :
    Expansion power 3 (20/7) (Finite.gamma 2 1 0 1 9 Finite.meanA Finite.dZero) := by
  rw [← spectral_mean,Expansion,tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' spectral_l1 (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with τ
  rw [Real.dist_eq,← mean_remainder,luminosity_integral,luminosity_integral,
    ← integral_sub (integrable_remainder τ) spectral_integrable]
  exact abs_integral_le_integral_abs

end HawkingRadiation.Charged
