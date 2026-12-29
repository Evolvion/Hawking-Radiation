import HawkingRadiation.MomentControl
import HawkingRadiation.MomentAnchor
import HawkingRadiation.StabilityQualitative

/-! # The optical profile at equality in the cold slope

At a fixed cut the model wall spends the full leading exterior cost.
The qualitative first-order wave estimate then bounds the optical
budget by the sharp interior cost. This step uses no rate of approach
to equality.
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Density Transfer HawkingRadiation.Uniform

namespace FixedWall.Trace

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ} (h : Trace e t ρ)
include h

theorem model_cost :
    Tendsto (fun n => (luminosity (model (e n) (t n) ρ)-1)/t n)
      atTop (𝓝 (Support.seriesMoment*muStar)) := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 h.window
  have hw (n : ℕ) := hj (n+j) (Nat.le_add_left _ _)
  have hc (n : ℕ) := model_mass (hw n).positive (hw n).cut (hw n).mass
  have hl := h.limit.comp (tendsto_add_atTop_nat j)
  have hr := hl.mul_const ρ
  have hs := hl.mul_const (ρ^2)
  rw [zero_mul] at hs hr
  have g : Wall (fun n => t (n+j)) (fun n => t (n+j)*ρ) (fun n => (e (n+j)).Mg ρ)
      (fun n => model (e (n+j)) (t (n+j)) ρ) muStar := by
    refine ⟨fun n => (hw n).positive,?_,fun n => (hc n).gap,hr,?_,
      h.fixed.comp (tendsto_add_atTop_nat j),fun n => (hc n).wall,
      fun n => (model_data (hw n).positive (hw n).cut (hw n).mass).measurable⟩
    · intro n
      have hh := (hw n).large.le
      exact zero_lt_one.trans_le (((e (n+j)).mass_ge_one hh).trans ((e (n+j)).M_le_Mg hh))
    apply hs.congr'
    filter_upwards with n
    have hu := (hw n).positive
    simp only [Function.comp_apply]
    field_simp
  simp_rw [luminosity_integral]
  exact (tendsto_add_atTop_iff_nat j).mp g.cost

theorem sharp (c : CoreLimit e t) (hρ : 60 ≤ ρ) (hb : Inner.Base e t ρ)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) :
    Sharp e t (startSeq ρ (offset ρ) e t) (paths ρ (offset ρ) e t) := by
  have hp := (offset_pos hρ).le
  obtain ⟨a,ha,hf⟩ := hb.floor
  have ho := path_limit (f := e) c hρ hp hb.scale ha hf
  refine ⟨c,ho,?_,?_,?_⟩
  · have hh := c.cold.const_mul (|offset ρ|+ρ/a)
    rw [mul_zero] at hh
    refine tendsto_const_nhds.squeeze' hh (ho.mono fun _ hn => hn.start.1.le) ?_
    filter_upwards [hf] with n hn
    exact Moment.start_cap (scale_pos c.scale n) ha hρ hn
  · have hh := c.cold.const_mul (Moment.upper (AStar/2) a)
    rw [mul_zero] at hh
    refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ =>
      (y_pos _ (by norm_num : (1:ℝ) < 101/100)).le) ?_
    filter_upwards [ho,hf,c.fixed.eventually_const_lt (half_lt_self AStar_pos)] with n hn hg hl
    exact Moment.initial hn (half_pos AStar_pos) hl.le ha
      (hg _ (left_mem_Icc.mpr (by linarith)))
  have ht := ((h.model_cost.sub (he.const_mul (4*π))).add
    (h.control.first_order c hb hρ hp))
  have hs : Support.seriesMoment*muStar-4*π*sigmaStar+0 = -target := by
    rw [sigmaStar,mul_div_cancel₀ _ (by positivity)]
    unfold cost target; ring
  rw [hs] at ht
  apply (Lower.of_tendsto ht).mono
  filter_upwards [h.window] with n hn
  have hw := order hn.positive hρ hn.mass
  have hh := Moment.radial_nonneg ρ (t n) (harmonic ρ (offset ρ) (e n))
  simp only [slope,c.scale,Function.comp_apply,Inner.errorSeq,Inner.discrepancy,
    scaled,Density.inner,full,startSeq,paths]
  have hu := hn.positive
  field_simp
  linarith only [hw,hh]

end FixedWall.Trace

namespace Cold

variable {e : ℕ → Exterior} {ρ : ℝ} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
include h he

theorem throat_profile (hρ : 60 ≤ ρ) :
    Sharp e (horizonScale ∘ e)
      (startSeq ρ (FixedWall.offset ρ) e (horizonScale ∘ e))
      (paths ρ (FixedWall.offset ρ) e (horizonScale ∘ e)) := by
  obtain ⟨c,hv,hs⟩ := h.rigidity he
  have ht := FixedWall.trace_of_core c hρ (h.fixed_mass he hρ) hv
  apply ht.sharp c hρ _ he
  refine ⟨.of_forall c.scale,⟨_,half_pos floorValue_pos,?_⟩,hs⟩
  filter_upwards [h.uniform_fields he hρ (half_pos floorValue_pos),
    (cold_scale c.cold c.scale).eventually (reference_floor hρ)] with n hn hf
  intro x hx
  linarith only [(abs_lt.mp (hn x hx).1).1,hf x hx]

end Cold

end HawkingRadiation
