import HawkingRadiation.LayerAttainment

/-! # A smooth reference at prescribed temperature

Choose the smoothing parameter at each prescribed temperature.
No monotonicity of the map from the parameter to temperature is needed.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

theorem ColdLimit.comp {ι κ : Type*} {φ : Filter ι} {ψ : Filter κ}
    {e : ι → Exterior} {A μ : ℝ} (h : ColdLimit e φ A μ)
    {f : κ → ι} (hf : Tendsto f ψ φ) : ColdLimit (e ∘ f) ψ A μ := by
  obtain ⟨a,ha,ha',hA⟩ := h.inner
  obtain ⟨r,hr,hm⟩ := h.outer
  exact ⟨h.temperature.comp hf, h.positive,
    ⟨a ∘ f, hf.eventually ha, ha'.comp hf, hA.comp hf⟩,
    ⟨r ∘ f, hr.comp hf, hm.comp hf⟩⟩

namespace Layer

variable {ι : Type} [Paths ι] {l : ι} (hl : l ∈ Paths.domain)

def parameter (τ : ℝ) : ℝ := by
  classical
  exact if h : ∃ δ ∈ Ioc (0:ℝ) (1/4), (family hl δ).τ = τ then
    Classical.choose h else 1/4

theorem parameter_spec :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), parameter hl τ ∈ Ioc (0:ℝ) (1/4) ∧
        (family hl (parameter hl τ)).τ = τ := by
  obtain ⟨b,hb,h⟩ := family_small_temps hl
  filter_upwards [Ioc_mem_nhdsGT hb] with τ hτ
  rw [parameter, dite_eq_left (h τ hτ)]
  exact Classical.choose_spec (h τ hτ)

theorem parameter_tendsto : Tendsto (parameter hl) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  obtain ⟨d, _, hd⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1/4 by norm_num)) (continuous_A hl 0).continuousOn
  have ha : 0 < A l d 0 := exp_pos _
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := hid.div_const (A l d 0)
  rw [zero_div] at ht
  have hp := parameter_spec hl
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.squeeze' ht
    (hp.mono fun _ h => h.1.1.le) ?_, hp.mono fun _ h => h.1.1⟩
  filter_upwards [hp] with τ h
  have he := h.2
  rw [family_eq hl h.1, exterior_temperature] at he
  exact (le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left
    (hd (Ioc_subset_Icc_self h.1)) h.1.1.le).trans_eq he)

end Layer

/-- Smooth reference exterior, indexed by dimensionless temperature. -/
def reference : ℝ → Exterior := Layer.family lStar_mem ∘ Layer.parameter lStar_mem

theorem reference_temperature : ∀ᶠ τ in 𝓝[>] (0:ℝ), (reference τ).τ = τ :=
  (Layer.parameter_spec lStar_mem).mono fun _ h => h.2

theorem reference_smooth (τ : ℝ) : Layer.Smooth (reference τ) := Layer.family_smooth _ _

theorem reference_rates {ρ : ℝ} (hρ : 6 ≤ ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ τ in 𝓝[>] (0:ℝ),
    |(reference τ).A (101/100) - AStar| ≤ K * τ^2 ∧
    |(reference τ).Mg ρ - muStar * (1-τ/(2*AStar))| ≤ K * τ^2 := by
  obtain ⟨K,hK,hs⟩ := Layer.temperature_rates lStar_mem
  refine ⟨K,hK,?_⟩
  filter_upwards [Layer.parameter_spec lStar_mem] with τ h
  have hr := hs _ h.1
  dsimp only at hr
  rw [h.2, Layer.family_eq lStar_mem h.1, Layer.exterior_mass lStar_mem h.1 (le_refl 6)] at hr
  rw [reference, Function.comp_apply, Layer.family_eq lStar_mem h.1,
    Layer.exterior_mass lStar_mem h.1 hρ]
  have he : (Layer.exterior lStar_mem h.1).A (101/100) =
      (Layer.exterior lStar_mem h.1).A 1 :=
    (Layer.core_region lStar_mem h.1 (r := 101/100) (by norm_num) (by norm_num)).2.1.trans
      (Layer.core_region lStar_mem h.1 zero_lt_one (by norm_num)).2.1.symm
  rw [he]
  exact hr

theorem reference_cold : ColdLimit reference (𝓝[>] (0:ℝ)) AStar muStar :=
  (Layer.attained lStar_mem).comp (Layer.parameter_tendsto lStar_mem)

end HawkingRadiation
