import HawkingRadiation.PhysicalInfimum
import HawkingRadiation.AngularExtended
import HawkingRadiation.ReferenceWave

/-! # Sharp first-order asymptotics at prescribed temperature

The infimum is taken separately at each temperature. Positivity supplies
the lower comparison for all higher modes. The smooth reference supplies
the upper comparison. The extended integral version includes arbitrary
exteriors even if a particular spectrum were to have infinite power.
-/

open Filter Set Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

theorem reference_total_slope :
    Tendsto (fun τ => (Angular.power (reference τ)-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := reference_spherical_slope.add (Angular.power_limit.mul ht)
  rw [zero_mul,add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hu : 0 < τ := hτ
  field_simp
  ring

theorem sharp_spherical :
    Tendsto (fun τ => (leastPower sphericalPower τ-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar) :=
  leastPower_sharp (fun _ _ => le_rfl) reference_spherical_slope

theorem sharp_total :
    Tendsto (fun τ => (leastPower Angular.power τ-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar) :=
  leastPower_sharp (fun e _ => Angular.power_ge e) reference_total_slope

/-- All feasible total powers, with the nonnegative integral and sum. -/
def extendedInfimum (τ : ℝ) : ℝ≥0∞ :=
  ⨅ e : Exterior, ⨅ _ : Layer.Smooth e, ⨅ _ : e.τ = τ, Angular.extendedPower e

theorem extended_bounds :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), extendedInfimum τ ≠ ∞ ∧
      leastPower sphericalPower τ ≤ (extendedInfimum τ).toReal ∧
      (extendedInfimum τ).toReal ≤ Angular.power (reference τ) := by
  filter_upwards [Angular.reference_extended,reference_temperature,uniform_slope sigmaStar_pos]
    with τ ha ht hl
  have hu : extendedInfimum τ ≤ ENNReal.ofReal (Angular.power (reference τ)) := by
    rw [← ha]
    exact iInf_le_of_le (reference τ) (iInf_le_of_le (reference_smooth τ) (iInf_le _ ht))
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hh : ENNReal.ofReal (leastPower sphericalPower τ) ≤ extendedInfimum τ := by
    refine le_iInf fun e => le_iInf fun he => le_iInf fun hτ => ?_
    have hb : BddBelow (powers sphericalPower τ) := by
      refine ⟨1+0*τ,?_⟩
      rintro _ ⟨f,_,h,rfl⟩
      exact (hl f h).le
    exact (ENNReal.ofReal_le_ofReal (csInf_le hb ⟨e,he,hτ,rfl⟩)).trans (Angular.extended_ge e)
  have hP : 0 ≤ Angular.power (reference τ) :=
    (show 0 ≤ sphericalPower (reference τ) by linarith only [hl _ ht]).trans
      (Angular.power_ge _)
  exact ⟨hf, (ENNReal.ofReal_le_iff_le_toReal hf).mp hh,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hP)⟩

theorem sharp_extended :
    Tendsto (fun τ => ((extendedInfimum τ).toReal-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar) := by
  refine sharp_spherical.squeeze' reference_total_slope ?_ ?_
  · filter_upwards [extended_bounds,self_mem_nhdsWithin] with τ hh ht
    exact div_le_div_of_nonneg_right (sub_le_sub hh.2.1 (le_refl 1)) (show 0 < τ from ht).le
  filter_upwards [extended_bounds,self_mem_nhdsWithin] with τ hh ht
  exact div_le_div_of_nonneg_right (sub_le_sub hh.2.2 (le_refl 1)) (show 0 < τ from ht).le

/-- The same strictly positive lower margin and a common upper bound for
both infima, valid for every sufficiently small positive temperature. -/
theorem sharp_enclosure :
    ∀ᶠ τ in 𝓝[>] (0:ℝ),
      1+2.93987*τ < leastPower sphericalPower τ ∧
      leastPower sphericalPower τ ≤ (extendedInfimum τ).toReal ∧
      (extendedInfimum τ).toReal < 1+2.93989*τ := by
  filter_upwards [sharp_spherical.eventually_const_lt sigmaStar_enclosure.1,
    sharp_extended.eventually_lt_const sigmaStar_enclosure.2,extended_bounds,self_mem_nhdsWithin]
    with τ hl hu hb ht
  rw [lt_div_iff₀ (show 0 < τ from ht)] at hl
  rw [div_lt_iff₀ (show 0 < τ from ht)] at hu
  exact ⟨by linarith,hb.2.1,by linarith⟩

end HawkingRadiation
