import HawkingRadiation.ChargedResponse

/-! # Fixed-frequency quadratic response on physical charged exteriors -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

open HawkingRadiation.Uniform

def spectralLog (k : ℝ) := 20/7*(k^2/Spectrum.meanSquare)
def spectralPart (k : ℝ) :=
  response k/(4*π)^2 - k/4 + spectralLog k*log (4*π)

def spectralRemainder (τ k : ℝ) :=
  quadraticPart (fun z => exteriorSpectrum (exterior z) k)
    (Spectrum.correction 2 1 k) (spectralLog k) τ

def movingResponse (τ k : ℝ) := residual τ (τ/(4*π)) k (spectrum τ k)
def shiftRate (τ : ℝ) :=
  20/7/Spectrum.meanSquare*log (4*π) + (-12+11/3*τ)*τ*(log (1/τ)+log (4*π))/(4*π)^2

theorem small : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Ioc (0:ℝ) (1/4) ∧ τ/(4*π)*12 ≤ 1 := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := (ht.div_const (4*π)).mul_const 12
  rw [zero_div,zero_mul] at hu
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4),hu.eventually_lt_const zero_lt_one] with τ hτ h₁ h₂
  exact ⟨⟨hτ,h₁.le⟩,h₂.le⟩

theorem physical {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) (1/4)) :
    PhysicalSpectrum (thermal (exterior τ) (τ/(4*π))) (τ/(4*π)) (spectrum τ) := by
  have hh := exteriorSpectrum_physical (exterior τ)
  rw [horizonScale,temperature ⟨hτ.1,by linarith [hτ.2]⟩] at hh
  exact hh

theorem moving_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => movingResponse τ k) (𝓝[>] (0:ℝ)) (𝓝 (response k)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro τ ht
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually small)
  let θ (n : ℕ) := τ (n+j)
  have he (n : ℕ) : θ n ∈ Ioc (0:ℝ) (1/4) := (hj _ (Nat.le_add_left _ _)).1
  have hx : Tendsto θ atTop (𝓝[>] 0) := ht.comp (tendsto_add_atTop_nat j)
  have hc := (tendsto_nhdsWithin_iff.mp hx).1.div_const (4*π)
  rw [zero_div] at hc
  choose N w hw using fun n => (family (he n)).problems (physical (he n)) hk
  have hh : Sequence w θ := ⟨hw,hc⟩
  apply (tendsto_add_atTop_iff_nat j).mp
  exact hh.response_limit

theorem moving_bound :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k, 0 < k → |movingResponse τ k| ≤ control k := by
  filter_upwards [small] with τ hτ k hk
  obtain ⟨_,_,h⟩ := (family hτ.1).problems (physical hτ.1) hk
  exact h.residual_bound hτ.2

theorem shift_rate : Tendsto shiftRate (𝓝[>] (0:ℝ))
    (𝓝 (20/7/Spectrum.meanSquare*log (4*π))) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun τ : ℝ => τ*log (1/τ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def,one_div] using
      (continuous_mul_log.continuousAt.tendsto.comp ht).neg
  have hh := ((((ht.const_mul (11/3)).const_add (-12)).mul
    (hl.add (ht.mul_const (log (4*π))))).div_const ((4*π)^2)).const_add
      (20/7/Spectrum.meanSquare*log (4*π))
  rw [zero_mul,add_zero,mul_zero,zero_div,add_zero] at hh
  apply hh.congr'
  filter_upwards with τ
  unfold shiftRate
  ring

theorem decomposition {τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k) :
    spectralRemainder τ k = movingResponse τ k/(4*π)^2 - k/4 + shiftRate τ*k^2 := by
  have he : log (1/(τ/(4*π))) = log (1/τ)+log (4*π) := by
    rw [show 1/(τ/(4*π)) = 1/τ*(4*π) by field_simp,log_mul (by positivity) (by positivity)]
  unfold spectralRemainder quadraticPart spectralLog movingResponse residual spectrum
    shiftRate drift mass charge
  rw [he,planck_mean_square,loss_eq hk,Spectrum.correction]
  field_simp
  ring

theorem spectral_tendsto {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => spectralRemainder τ k) (𝓝[>] (0:ℝ)) (𝓝 (spectralPart k)) := by
  have hh := (((moving_limit hk).div_const ((4*π)^2)).sub_const (k/4)).add
    (shift_rate.mul_const (k^2))
  rw [show 20/7/Spectrum.meanSquare*log (4*π)*k^2 = spectralLog k*log (4*π)
    by unfold spectralLog; ring] at hh
  exact hh.congr' (small.mono fun _ he => (decomposition he.1.1 hk).symm)

theorem spectral_expansion {k : ℝ} (hk : 0 < k) :
    Expansion (fun τ => exteriorSpectrum (exterior τ) k)
      (Spectrum.correction 2 1 k) (spectralLog k) (spectralPart k) :=
  spectral_tendsto hk

end HawkingRadiation.Charged
