import HawkingRadiation.OutgoingRate
import HawkingRadiation.InnerSeries

/-! # A qualitative outgoing phase error suffices for the first bound -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open Density HawkingRadiation.Inner

open HawkingRadiation.Uniform

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {ρ π₀ z : ℝ} {p : Prop}

def Trace.control (h : Trace e t ρ) :
    Inner.Control e t (fun n => actual (e n) (t n) ρ) ρ (offset ρ) False := by
  refine ⟨2,FixedWall.Window.bound ρ,fun n => FixedWall.Window.tolerance (e n) (t n) ρ,
    by norm_num,by linarith [FixedWall.Window.bound_large ρ],
    ?_,?_,?_,h.compact,h.small,?_⟩
  · filter_upwards with n
    have hh := deviation_nonneg (e n) (t n) ρ
    unfold FixedWall.Window.tolerance
    positivity
  · exact (h.tolerance_limit.eventually_lt_const
      (by linarith [FixedWall.Window.bound_large ρ] : 0 < FixedWall.Window.bound ρ)).mono
      fun _ hh => hh.le
  · filter_upwards [h.window] with n hn using hn.data.finite
  filter_upwards [h.window] with n hn
  intro k hk
  obtain ⟨P,ho,hP⟩ := hn.data.waves k hk
  obtain ⟨w,hw⟩ := hn.data.reflect_wave k
  refine ⟨P,ho,hP,?_,False.elim⟩
  rw [hP]
  exact (hn.disk ho hw hk (by simp : FixedWall.Window.tolerance (e n) (t n) ρ +
    |offset ρ-offset ρ| ≤ FixedWall.Window.tolerance (e n) (t n) ρ) le_rfl).1

theorem error_bound (c : CoreLimit f t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (b : Inner.Base e t ρ) (d : Inner.Control e t N ρ π₀ p)
    (hr : Tendsto d.δ atTop (𝓝 0)) (hz : 0 < z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |errorSeq e t ρ π₀ N n| ≤ K*(t n)^2 + z*t n*momentSeq e t ρ π₀ n := by
  obtain ⟨B,hB,hs⟩ := d.samples c b hρ hπ
  have hp : 0 < B := by linarith
  let W := ∫ k in Ioi 0, envelope B k
  have hw : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun _ hk => (envelope_pos hp hk).le
  have hc := (c.cold.add (hr.div_const d.C)).const_mul W
  rw [zero_div,zero_add,mul_zero] at hc
  have hu := (d.low_limit hs).abs
  rw [abs_zero] at hu
  refine ⟨W+1,by positivity,?_⟩
  filter_upwards [hs,d.envelope_bound hs,hc.eventually_lt_const hz,
    hu.eventually_lt_const zero_lt_one] with n hn he hl hi
  have ht := hn.core.pos
  have hh : 0 ≤ t n*momentSeq e t ρ π₀ n := mul_nonneg ht.le hn.linear_nonneg
  have hv := abs_sub_le (errorSeq e t ρ π₀ N n) (d.smallSeq n) 0
  rw [sub_zero,sub_zero] at hv
  rw [abs_div,abs_of_nonneg (sq_nonneg (t n)),div_lt_iff₀ (sq_pos_of_pos ht)] at hi
  change _ ≤ W*_ at he
  linarith only [hv,he,hi,mul_le_mul_of_nonneg_right hl.le hh]

theorem ref_optimal (c : CoreLimit e t) :
    Cold (refs e) ∧ Tendsto (slope (refs e) (sphericalPower ∘ refs e)) atTop (𝓝 sigmaStar) := by
  have ht := cold_scale c.cold c.scale
  have hu : (fun n => (refs e n).τ) =ᶠ[atTop] (fun n => (e n).τ) :=
    ht.eventually reference_temperature
  refine ⟨((tendsto_nhdsWithin_iff.mp ht).1).congr' hu.symm,?_⟩
  apply (reference_spherical_slope.comp ht).congr'
  filter_upwards [hu] with n hn
  rw [slope,hn]
  rfl

theorem base (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Inner.Base e (horizonScale ∘ e) ρ :=
  ⟨.of_forall h.core.scale,⟨_,half_pos floorValue_pos,(h.floors hρ).mono fun _ hn => hn.1⟩,
    h.spectrum⟩

theorem base_ref (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Inner.Base (refs e) (horizonScale ∘ e) ρ := by
  obtain ⟨hc,hs⟩ := ref_optimal h.core
  exact ⟨(h.cold.eventually reference_temperature).mono (fun n hn => hn.trans (h.core.scale n)),
    ⟨_,half_pos floorValue_pos,(h.floors hρ).mono fun _ hn => hn.2⟩,(hc.rigidity hs).2.2⟩

theorem leading_residual (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => residual (e n) (horizonScale (e n)) ρ (offset ρ)/horizonScale (e n))
      atTop (𝓝 0) := by
  have ha := (trace_actual h hρ).control.first_order h.core (base h hρ) hρ (offset_pos hρ).le
  have hb := (trace_reference h.core hρ).control.first_order h.core (base_ref h hρ) hρ (offset_pos hρ).le
  have hh := ha.sub hb
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [← sub_div]
  unfold errorSeq discrepancy residual lossChange loss power
  simp only [Function.comp_apply]
  ring

end HawkingRadiation.FixedWall
