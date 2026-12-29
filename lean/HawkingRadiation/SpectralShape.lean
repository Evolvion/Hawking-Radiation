import HawkingRadiation.SpectralDensity

/-! # Quadratic spectral shape before normalization -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum

def responseLog (κ k : ℝ) := κ*(k^2/meanSquare)

def rawError (D : ℝ → ℝ → ℝ) (μ A κ : ℝ) (S : ℝ → ℝ) (τ k : ℝ) :=
  quadraticPart (fun z => D z k) (correction μ A k) (responseLog κ k) τ * p k - S k*p k

/-- The measured spectrum, its integrated expansion, and the integrable
finite part in scaled frequency. -/
structure Shape (D : ℝ → ℝ → ℝ) (μ A κ γ : ℝ) (S : ℝ → ℝ) : Prop where
  density : ∀ τ, Density (D τ)
  power : Expansion (luminosity ∘ D) (powerSlope μ A) κ γ
  finite : FinitePower S
  error : Vanishes (rawError D μ A κ S)

variable {D E : ℝ → ℝ → ℝ} {μ A κ γ : ℝ} {S : ℝ → ℝ}

theorem log_integrable (κ : ℝ) : IntegrableOn (fun k => responseLog κ k*p k) (Ioi 0) := by
  refine ((integrable_moment 2).const_mul (κ/meanSquare)).congr ?_
  filter_upwards with k
  unfold responseLog
  ring

theorem raw_integrable (hd : ∀ τ, Density (D τ)) (hs : FinitePower S) (μ A κ τ : ℝ) :
    IntegrableOn (rawError D μ A κ S τ) (Ioi 0) := by
  have hh := ((((hd τ).finite.raw.sub integrable_p).sub
    ((integrable_correction μ A).const_mul τ)).div_const (τ^2)).sub
    ((log_integrable κ).const_mul (log (1/τ)))
  refine (hh.sub hs.raw).congr ?_
  filter_upwards with k
  simp only [Pi.sub_apply,rawError,quadraticPart]
  ring

theorem Shape.of_planck (hd : ∀ τ, Density (D τ))
    (hp : Expansion (luminosity ∘ D) (powerSlope μ A) κ γ) (hs : FinitePower S)
    (hl : Tendsto (fun τ => ∫ k in Ioi 0,
      |quadraticPart (fun z => D z k) (correction μ A k) (κ*(k^2/meanSquare)) τ * weight k -
        S k*weight k|) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Shape D μ A κ γ S := by
  refine ⟨hd,hp,hs,raw_integrable hd hs μ A κ,?_⟩
  have hh := hl.const_mul (π^4/15)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards with τ
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  dsimp only [rawError,responseLog,weight]
  rw [← abs_of_pos (by positivity : 0 < π^4/15),← abs_mul]
  congr 1
  field_simp

theorem Shape.transfer (h : Shape D μ A κ γ S) (he : ∀ τ, Density (E τ))
    (hle : ∀ τ k, 0 < k → D τ k ≤ E τ k)
    (hp : Tendsto (fun τ => (luminosity (E τ)-luminosity (D τ))/τ^2)
      (𝓝[>] 0) (𝓝 0)) : Shape E μ A κ γ S := by
  refine ⟨he,h.power.transfer hp,h.finite,?_⟩
  have hh : Vanishes (fun τ k => (E τ k*p k - D τ k*p k)/τ^2) := by
    refine ⟨fun τ => ((he τ).finite.raw.sub (h.density τ).finite.raw).div_const _,?_⟩
    have hu := hp.const_mul mass
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards with τ
    have hi := (he τ).finite.raw
    have hj := (h.density τ).finite.raw
    have hpos : ∀ᵐ k ∂volume.restrict (Ioi 0), 0 ≤ (E τ k*p k-D τ k*p k)/τ^2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact div_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (hle τ k hk) (p_pos hk).le)) (sq_nonneg _)
    rw [integral_congr_ae (hpos.mono (fun _ hx => abs_of_nonneg hx)),integral_div,
      integral_sub hi hj,luminosity,luminosity,← sub_div,div_right_comm,
      mul_div_cancel₀ _ mass_pos.ne']
    rfl
  refine (h.error.add hh).congr ?_
  intro τ k
  unfold rawError quadraticPart
  ring

end HawkingRadiation.Spectrum
