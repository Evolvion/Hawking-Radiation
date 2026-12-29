import HawkingRadiation.ReferenceWaveOrbit
import HawkingRadiation.ThinConcentration

/-! # Matching the smooth narrowing layer to the wave problem -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Thin

open Layer

open Index HawkingRadiation.Uniform

theorem matching : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    Angular.Matched (exterior τ) (alpha/2) (delta τ) (outsideMass τ) := by
  filter_upwards [selected,lapse_limit.eventually_const_lt (half_lt_self alpha_pos)]
    with τ ht ha
  have hd := ht.1
  have h₀ : (exterior τ).A 1 = A five (delta τ) 0 := by
    rw [exterior,Function.comp_apply,family_eq valid hd]
    exact (core_region valid hd zero_lt_one (by norm_num)).2.1
  refine ⟨half_pos alpha_pos,ha.le,?_,hd,?_,?_,?_⟩
  · have hh := T_integral_nonpos valid (delta τ)
    have hp : 0 < 2-delta τ := by linarith [hd.2]
    exact ⟨(B_pos five 1 (by linarith [hd.2] : delta τ < 2)).le,
      (mul_le_of_le_one_right hp.le (exp_le_one_iff.mpr hh)).trans (sub_le_self _ hd.1.le)⟩
  · rw [h₀,exterior,Function.comp_apply,family_eq valid hd]
    exact exterior_temperature valid hd
  · intro r hr
    rw [h₀,exterior,Function.comp_apply,family_eq valid hd]
    have hh := core_region valid hd (zero_lt_one.trans_le hr.1) hr.2
    exact ⟨hh.1,hh.2.1⟩
  · intro r hr
    rw [exterior,Function.comp_apply,family_eq valid hd]
    exact ⟨(vacuum_region valid hd hr).1,(vacuum_region valid hd hr).2.1⟩

theorem ready : ∀ᶠ τ in 𝓝[>] (0:ℝ), (exterior τ).τ = τ ∧
    ReferenceWave.Profile (exterior τ) (horizonScale (exterior τ))
      (alpha/2) (delta τ) (outsideMass τ) := by
  filter_upwards [selected,matching] with τ ht hm
  exact ⟨ht.2,hm,by unfold horizonScale; field_simp⟩

end HawkingRadiation.Thin
