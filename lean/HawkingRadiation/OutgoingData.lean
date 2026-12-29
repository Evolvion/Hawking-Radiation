import HawkingRadiation.OutgoingDisk

/-! # Wall data for the physical and reference profiles -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Density Transfer

open Window
variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ}

namespace Trace

theorem tolerance_limit (h : Trace e t ρ) :
    Tendsto (fun n => tolerance (e n) (t n) ρ) atTop (𝓝 0) := by
  have hh := (((h.fixed.sub_const muStar).abs.add
    (((h.visible 1 zero_lt_one).sub_const muStar).abs)).const_mul 8).add
      (h.limit.sqrt.const_mul 2)
  simpa only [sub_self,abs_zero,zero_add,mul_zero,sqrt_zero,tolerance,deviation] using hh

def weak (h : Trace e t ρ) :
    Inner.WeakWallData e t (fun n => actual (e n) (t n) ρ) ρ 0 := by
  let C := max (Window.bound ρ) (1+|offset ρ|)
  have hc : Window.bound ρ ≤ C := le_max_left _ _
  have hp := (bound_large ρ).trans hc
  refine ⟨2,C,fun _ => C,by norm_num,by linarith,.of_forall fun _ => by linarith,
    .of_forall fun _ => le_rfl,?_,h.compact,h.small,?_⟩
  · filter_upwards [h.window] with n hn using hn.data.finite
  filter_upwards [h.window,h.tolerance_limit.eventually_lt_const zero_lt_one] with n hn hu
  intro k hk
  obtain ⟨P,ho,hP⟩ := hn.data.waves k hk
  obtain ⟨w,hw⟩ := hn.data.reflect_wave k
  refine ⟨P,ho,hP,?_⟩
  rw [hP]
  exact hn.disk ho hw hk (by
    rw [sub_zero]
    exact (add_le_add_left hu.le _).trans (le_max_right _ _)) hc

def strong (h : Trace e t ρ)
    (hr : Tendsto (fun n => tolerance (e n) (t n) ρ * scaleLog (t n)) atTop (𝓝 0)) :
    Inner.WallData e t (fun n => actual (e n) (t n) ρ) ρ (offset ρ) := by
  refine ⟨2,Window.bound ρ,fun n => tolerance (e n) (t n) ρ,by norm_num,by linarith [bound_large ρ],
    ?_,hr,?_,h.compact,h.small,?_⟩
  · filter_upwards with n
    have hh := deviation_nonneg (e n) (t n) ρ
    unfold tolerance
    positivity
  · filter_upwards [h.window] with n hn using hn.data.finite
  filter_upwards [h.window] with n hn
  intro k hk
  obtain ⟨P,ho,hP⟩ := hn.data.waves k hk
  obtain ⟨w,hw⟩ := hn.data.reflect_wave k
  refine ⟨P,ho,hP,?_⟩
  rw [hP]
  exact (hn.disk ho hw hk (by simp : tolerance (e n) (t n) ρ + |offset ρ-offset ρ| ≤
    tolerance (e n) (t n) ρ) le_rfl).1

end Trace

theorem trace_reference (c : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Trace (fun n => reference (e n).τ) t ρ := by
  have ht := cold_scale c.cold c.scale
  have hu := ht.eventually Angular.reference_matching
  have hl := ReferenceWave.reference_limits.2.comp ht
  have general (R : ℕ → ℝ) (hr : ∀ᶠ n in atTop, 6 ≤ R n) :
      Tendsto (fun n => (reference (e n).τ).Mg (R n)) atTop (𝓝 muStar) := by
    refine hl.congr' ?_
    filter_upwards [hu,hr] with n hn hR
    obtain ⟨δ,μ,hh⟩ := hn
    exact (matched_mass hh (le_refl 6)).trans (matched_mass hh hR).symm
  refine trace_of_core c hρ (general (fun _ => ρ) (.of_forall fun _ => by linarith)) ?_
  intro B hB
  apply general
  have hp := c.cold.const_mul 6
  rw [mul_zero] at hp
  filter_upwards [hp.eventually_lt_const hB] with n hn using
    (le_div_iff₀ (scale_pos c.scale n)).mpr hn.le

theorem trace_actual (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Trace e (horizonScale ∘ e) ρ := trace_of_core h.core hρ (h.mass hρ) h.visible

def weak_data (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Inner.WeakWallData e (horizonScale ∘ e)
      (fun n => actual (e n) (horizonScale (e n)) ρ) ρ 0 :=
  (trace_actual h hρ).weak

def weak_reference (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Inner.WeakWallData (fun n => reference (e n).τ) (horizonScale ∘ e)
      (fun n => actual (reference (e n).τ) (horizonScale (e n)) ρ) ρ 0 :=
  (trace_reference h.core hρ).weak

end HawkingRadiation.FixedWall
