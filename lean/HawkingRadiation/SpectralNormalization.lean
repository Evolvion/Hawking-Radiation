import HawkingRadiation.SpectralShape

/-! # Subtracting the full change in integrated power -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum

def secondDensity (μ A γ : ℝ) (S : ℝ → ℝ) (k : ℝ) :=
  S k*p k-γ*p k-powerSlope μ A*linearDensity μ A k

def shapeError (D : ℝ → ℝ → ℝ) (μ A κ γ : ℝ) (S : ℝ → ℝ) (τ k : ℝ) :=
  (normalized (D τ) k*p k-p k-τ*linearDensity μ A k)/τ^2 -
    log (1/τ)*logDensity κ k - secondDensity μ A γ S k

variable {D : ℝ → ℝ → ℝ} {μ A κ γ : ℝ} {S : ℝ → ℝ}

theorem first_integrable (μ A : ℝ) : IntegrableOn (linearDensity μ A) (Ioi 0) := by
  unfold linearDensity
  simp only [sub_mul,IntegrableOn]
  exact (integrable_correction μ A).sub (integrable_p.const_mul _)

theorem second_integrable (μ A γ : ℝ) (hs : FinitePower S) :
    IntegrableOn (secondDensity μ A γ S) (Ioi 0) :=
  (hs.raw.sub (integrable_p.const_mul _)).sub ((first_integrable μ A).const_mul _)

theorem log_term (κ : ℝ) : IntegrableOn (logDensity κ) (Ioi 0) := by
  refine ((log_integrable κ).sub (integrable_p.const_mul κ)).congr ?_
  filter_upwards with k
  simp only [Pi.sub_apply,responseLog,logDensity,square]
  ring

namespace Shape

variable (h : Shape D μ A κ γ S)
include h

theorem error_integrable (τ : ℝ) : IntegrableOn (shapeError D μ A κ γ S τ) (Ioi 0) :=
  (((((h.density τ).normalize.finite.raw.sub integrable_p).sub
    ((first_integrable _ _).const_mul _)).div_const _).sub
      ((log_term _).const_mul _)).sub (second_integrable _ _ _ h.finite)

theorem log_error : Tendsto (fun τ => (luminosity (D τ)-1)*log (1/τ))
    (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := (continuous_mul_log.continuousAt.tendsto.comp ht).neg
  simp only [Function.comp_def,zero_mul,neg_zero] at hu
  have hh := h.power.linear.mul hu
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hp : 0 < τ := hτ
  simp only [Function.comp_apply,one_div,log_inv]
  field_simp

theorem normalize : Vanishes (shapeError D μ A κ γ S) := by
  have hl := h.power.linear.sub_const (powerSlope μ A)
  have hc := (Tendsto.sub_const h.power γ)
  have hu := h.power.power.sub_const 1
  rw [sub_self] at hl hc hu
  have hw := h.error.sub (Vanishes.fixed integrable_p hc)
  have hx := hw.sub (Vanishes.fixed (first_integrable μ A) hl)
  have hy := hx.sub (Vanishes.fixed (log_term κ) h.log_error)
  have hz := hy.sub (Vanishes.fixed (second_integrable μ A γ h.finite) hu)
  have hh := hz.mul (h.power.power.inv₀ one_ne_zero)
  refine hh.eventual h.error_integrable ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  intro k
  have ht : 0 < τ := hτ
  have hp := (h.density τ).power_pos
  simp only [rawError,quadraticPart,shapeError,linearDensity,logDensity,
    responseLog,normalized,secondDensity,square,Function.comp_apply]
  field_simp
  ring

end Shape
end HawkingRadiation.Spectrum
