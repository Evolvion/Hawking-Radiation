import HawkingRadiation.SpectralNormalization

/-! # First and logarithmic variations of physical spectra -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Shape

variable {D : ℝ → ℝ → ℝ} {μ A κ γ : ℝ} {S : ℝ → ℝ}
  (h : Shape D μ A κ γ S)

include h

theorem linear {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (hp : ∀ n, 0 < τ n) :
    SpectralLimit τ (D ∘ τ) μ A := by
  refine ⟨hp,ht,fun n k hk => ((h.density _).positive k hk).le,
    fun n => (h.density _).finite.raw,?_⟩
  have hc : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (continuous_mul_log.continuousAt.tendsto.comp hc).neg
  simp only [Function.comp_def,zero_mul,neg_zero] at hl
  have hh := ((h.error.mul hc).add (Vanishes.fixed h.finite.raw hc)).add
    (Vanishes.fixed (log_integrable κ) hl)
  have he : Tendsto τ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hp⟩
  refine (hh.limit.comp he).congr' ?_
  filter_upwards with n
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  have hn := hp n
  simp only [Function.comp_apply,rawError,quadraticPart,one_div,log_inv]
  congr 1
  field_simp
  ring

theorem logarithmic {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (hp : ∀ n, 0 < τ n) :
    LogSpectralLimit τ (fun n => normalized (D (τ n))) μ A κ := by
  refine ⟨hp,ht,fun n k hk => ((h.density _).normalize.positive k hk).le,
    fun n => (h.density _).normalize.finite.raw,fun n => (h.density _).unit,?_⟩
  have hc : Tendsto (fun u : ℝ => log (1/u)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  have hl := hc.inv_tendsto_atTop
  have hh := (h.normalize.mul hl).add (Vanishes.fixed (second_integrable μ A γ h.finite) hl)
  have he : Tendsto τ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hp⟩
  refine (hh.limit.comp he).congr' ?_
  filter_upwards [he.eventually (hc.eventually (eventually_gt_atTop 0))] with n hn
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  have hu := hp n
  simp only [Pi.inv_apply,shapeError,logScale]
  congr 1
  field_simp
  ring

theorem ratio {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun τ => ((energyQuantile (D τ) v / energyQuantile (D τ) u) /
      (quantile v hv / quantile u hu) - 1 -
      τ*widthSlope μ A (quantile u hu) (quantile v hv)) / logScale τ)
      (𝓝[>] 0) (𝓝 (κ*(R2 (quantile v hv)-R2 (quantile u hu)))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro τ ht
  obtain ⟨h₀,h₁⟩ := tendsto_nhdsWithin_iff.mp ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 h₁
  have hp (n : ℕ) : 0 < τ (n+N) := hN _ (Nat.le_add_left _ _)
  rw [← tendsto_add_atTop_iff_nat N]
  exact (h.logarithmic (τ:=fun n => τ (n+N)) (h₀.comp (tendsto_add_atTop_nat N)) hp).interquantile_limit
    hu hv (fun n => Density.normalize_quantile (energy_spec (h.density (τ (n+N))) hu))
      (fun n => Density.normalize_quantile (energy_spec (h.density (τ (n+N))) hv))

end HawkingRadiation.Spectrum.Shape
