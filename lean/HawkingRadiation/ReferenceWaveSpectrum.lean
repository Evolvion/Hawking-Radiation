import HawkingRadiation.ReferenceWaveExpansion

/-! # The finite reference response at fixed frequency -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace ReferenceWave

def inverseRate (τ : ℝ) := (1/lapse τ-1/AStar)/τ
def massRate (τ : ℝ) := (mass τ-muStar)/τ

def spectralLog (k : ℝ) := kappaStar bStar * (k^2/Spectrum.meanSquare)

def spectralPart (k : ℝ) :=
  thermalResponse k/(4*π)^2 +
    (π*k*(-(muStar/(2*AStar))))/(4*π) + spectralLog k*log (4*π)

def spectralRemainder (τ k : ℝ) :=
  quadraticPart (fun z => exteriorSpectrum (reference z) k)
    (Spectrum.correction muStar AStar k) (spectralLog k) τ

theorem inverse_rate : Tendsto inverseRate (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := reference_rates (le_refl 6)
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ht.const_mul K
  rw [mul_zero] at hh
  have hz : Tendsto (fun τ => (lapse τ-AStar)/τ) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [hk,Angular.reference_matching,self_mem_nhdsWithin] with τ hu hv hw
    obtain ⟨_,_,h⟩ := hv
    have hp : 0 < τ := hw
    rw [Function.comp_apply,lapse,← (h.core (101/100) (by norm_num)).2,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hu.1]
  have ha := AStar_pos
  have he := hz.neg.div (frozen_lapse.tends.mul_const AStar) (by positivity)
  rw [neg_zero,zero_div] at he
  apply he.congr'
  filter_upwards with τ
  have hp : 0 < lapse τ := (reference τ).A_pos le_rfl
  rw [Pi.div_apply,inverseRate]
  field_simp
  ring

theorem mass_rate : Tendsto massRate (𝓝[>] (0:ℝ)) (𝓝 (-(muStar/(2*AStar)))) := by
  obtain ⟨K,_,hk⟩ := reference_rates (le_refl 6)
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ht.const_mul K
  rw [mul_zero] at hh
  have hm : Tendsto (fun τ => (mass τ-muStar*(1-τ/(2*AStar)))/τ)
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [hk,self_mem_nhdsWithin] with τ hu hw
    have hp : 0 < τ := hw
    rw [Function.comp_apply,mass,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hu.2]
  have he := hm.sub_const (muStar/(2*AStar))
  rw [zero_sub] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hu
  have hp : 0 < τ := hu
  rw [massRate]
  field_simp
  ring

def shiftRate (δ : ℝ → ℝ) (τ : ℝ) :=
  (Finite.kappa (mass τ) (lapse τ) (shift (reference τ) (scale τ) (δ τ)) 0*
    log (1/scale τ) - kappaStar bStar*log (1/τ))/Spectrum.meanSquare

theorem coefficient (μ A b : ℝ) :
    Finite.kappa μ A b 0/Spectrum.meanSquare = logTerm μ A b/(4*π)^2 := by
  rw [Finite.kappa,Finite.bPlus,logTerm,planck_mean_square]
  ring

variable {δ : ℝ → ℝ}
  (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Profile (reference τ) (scale τ) (AStar/2) (δ τ) (mass τ))

include h

theorem shift_rate : Tendsto (shiftRate δ) (𝓝[>] (0:ℝ))
    (𝓝 (kappaStar bStar*log (4*π)/Spectrum.meanSquare)) := by
  have hu := ((frozen_kappa h).rate.add ((frozen_kappa h).tends.mul_const (log (4*π)))).div_const
    Spectrum.meanSquare
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [conversion] with τ hτ
  rw [shiftRate,hτ.2.2]
  ring

omit h in
theorem decomposition (δ : ℝ → ℝ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k, 0 < k →
    spectralRemainder τ k = movingResponse δ τ k/(4*π)^2 +
      (π*k*massRate τ+Throat.loss k*inverseRate τ)/(4*π) + shiftRate δ τ*k^2 := by
  filter_upwards [conversion] with τ hτ k hk
  have hp := hτ.1
  unfold spectralRemainder quadraticPart spectralLog movingResponse remainder linearTerm
    shiftRate massRate inverseRate
  rw [sub_div,div_mul_eq_mul_div]
  simp only [Spectrum.correction,Throat.loss_eq hk,hτ.2.1,planck_mean_square,
    Finite.kappa,Finite.bPlus,kappaStar,logTerm]
  have ha := AStar_pos
  have hl : 0 < lapse τ := (reference τ).A_pos le_rfl
  field_simp
  ring

theorem spectral_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => spectralRemainder τ k) (𝓝[>] (0:ℝ)) (𝓝 (spectralPart k)) := by
  have hh := (((response_limit h hk).div_const ((4*π)^2)).add
    (((mass_rate.const_mul (π*k)).add (inverse_rate.const_mul (Throat.loss k))).div_const
      (4*π))).add ((shift_rate h).mul_const (k^2))
  rw [show kappaStar bStar*log (4*π)/Spectrum.meanSquare*k^2 = spectralLog k*log (4*π)
    by unfold spectralLog; ring] at hh
  rw [mul_zero,add_zero] at hh
  exact hh.congr' ((decomposition δ).mono fun _ he => (he k hk).symm)

end ReferenceWave

open ReferenceWave

theorem reference_spectral_expansion {k : ℝ} (hk : 0 < k) :
    Expansion (fun τ => exteriorSpectrum (reference τ) k)
      (Spectrum.correction muStar AStar k) (spectralLog k) (spectralPart k) := by
  obtain ⟨_,hd⟩ := profile
  exact spectral_limit hd hk

end HawkingRadiation
