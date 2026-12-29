import HawkingRadiation.WarmVerified
import HawkingRadiation.ColdBoxVerified
import HawkingRadiation.AngularFeasible
import HawkingRadiation.SharpCold

/-! # Strict finite-temperature bounds and the unattained global infimum -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

/-- The uniform estimate for the physical spherical mode. -/
theorem all_temperatures (e : Exterior) :
    1+e.τ/8 < sphericalPower e ∧ sphericalPower e ≤ Angular.power e := by
  refine ⟨?_,Angular.power_ge e⟩
  rcases le_total e.τ 0.11 with ht | ht
  · exact Uniform.cold_exterior_011 e ht
  · exact Uniform.warm_exterior_011 e ht

variable {P : Exterior → ℝ} {τ : ℝ}

/-- The fixed-temperature infimum inherits the non-strict estimate. -/
theorem infimum_floor (hp : ∀ e, sphericalPower e ≤ P e) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    1+τ/8 ≤ leastPower P τ := by
  refine le_csInf (Angular.feasible P hτ) ?_
  rintro _ ⟨e,_,rfl,rfl⟩
  exact (all_temperatures e).1.le.trans (hp e)

/-- Ratio to the blackbody luminosity, with the factor of four restored. -/
def blackbodyRatio (P : Exterior → ℝ) (e : Exterior) := 4*P e

theorem blackbody_strict (hp : ∀ e, sphericalPower e ≤ P e) (e : Exterior) :
    4 < blackbodyRatio P e := by
  unfold blackbodyRatio
  linarith only [e.temperature.1,(all_temperatures e).1,hp e]

theorem blackbody_glb (hp : ∀ e, sphericalPower e ≤ P e)
    (hu : Tendsto (fun τ => (P (reference τ)-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar)) :
    IsGLB (blackbodyRatio P '' {e | Layer.Smooth e}) 4 := by
  constructor
  · rintro _ ⟨e,_,rfl⟩
    exact (blackbody_strict hp e).le
  intro b hb
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := ((hu.mul ht).add_const 1).const_mul 4
  rw [mul_zero,zero_add,mul_one] at he
  refine ge_of_tendsto he ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have h : 0 < τ := hτ
  rw [div_mul_cancel₀ _ h.ne',sub_add_cancel]
  exact hb ⟨_,reference_smooth τ,rfl⟩

theorem blackbody_infima :
    IsGLB (blackbodyRatio sphericalPower '' {e | Layer.Smooth e}) 4 ∧
    IsGLB (blackbodyRatio Angular.power '' {e | Layer.Smooth e}) 4 :=
  ⟨blackbody_glb (fun _ => le_rfl) reference_spherical_slope,
    blackbody_glb Angular.power_ge reference_total_slope⟩

theorem cold_of_blackbody {e : ℕ → Exterior} (hp : ∀ e, sphericalPower e ≤ P e)
    (h : Tendsto (blackbodyRatio P ∘ e) atTop (𝓝 4)) : Cold e := by
  have hh := (h.sub_const 4).const_mul 2
  rw [sub_self,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => (e n).temperature.1.le) ?_
  intro n
  simp only [Function.comp_apply,blackbodyRatio]
  linarith only [(all_temperatures (e n)).1,hp (e n)]

end HawkingRadiation
