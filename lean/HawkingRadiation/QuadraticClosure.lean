import HawkingRadiation.InnerCommon
import HawkingRadiation.MomentSharp

/-! # Cancellation of the full inner correction for physical competitors -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open Density HawkingRadiation.Inner

open HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {ρ : ℝ}

/-- The two physical wall problems have the same integrated quadratic
correction after subtracting their respective positive phase integrals. -/
theorem cancelled (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => residual (e n) (horizonScale (e n)) ρ (offset ρ)/(horizonScale (e n))^2)
      atTop (𝓝 0) := by
  obtain ⟨he,hm⟩ := preliminary h hρ
  have hp := (offset_pos hρ).le
  have ha := (strong_data h hρ he).common_limit h.core (base h hρ) hρ hp
    (actual_sharp h hρ) EventuallyEq.rfl hm
  have hb := (strong_reference h hρ).common_limit h.core (base_ref h hρ) hρ hp
    (ref_sharp h.core hρ hp) (ref_time h.core) (ref_moment h hρ)
  have hh := ha.sub hb
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [← sub_div]
  unfold errorSeq discrepancy residual lossChange loss power
  simp only [Function.comp_apply]
  ring

theorem physical_comparison (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    CutComparison e ρ (offset ρ) :=
  cut_comparison h hρ (preliminary h hρ).1 (Lower.of_tendsto (cancelled h hρ))

end HawkingRadiation.FixedWall

namespace HawkingRadiation

theorem physical_wave_estimates : WaveEstimates := by
  intro e h
  have hr : (60:ℝ) ≤ 60 := le_rfl
  exact ⟨id,strictMono_id,60,hr,_,(FixedWall.offset_pos hr).le,FixedWall.physical_comparison h hr⟩

theorem physical_sequential : SequentialComparison sphericalPower :=
  physical_wave_estimates.sequential

theorem relative_quadratic :
    Tendsto (fun τ => (leastPower sphericalPower τ-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun τ => (leastPower Angular.power τ-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun τ => ((extendedInfimum τ).toReal-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) :=
  physical_wave_estimates.relative

end HawkingRadiation
