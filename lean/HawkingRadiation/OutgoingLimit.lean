import HawkingRadiation.OutgoingLow
import HawkingRadiation.OutgoingBand

/-! # Wall limits at fixed frequency and in a shrinking interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Density Transfer

structure Trace (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ : ℝ) : Prop where
  cold : Tendsto t atTop (𝓝[>] 0)
  fixed : Tendsto (fun n => (e n).Mg ρ) atTop (𝓝 muStar)
  visible : VisibleMass e t muStar
  window : ∀ᶠ n in atTop, Window (e n) (t n) ρ

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {k ρ : ℝ}

theorem trace_of_core (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hm : Tendsto (fun n => (f n).Mg ρ) atTop (𝓝 muStar)) (hv : VisibleMass f t muStar) :
    Trace f t ρ := by
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨c.cold,.of_forall (scale_pos c.scale)⟩,hm,hv,?_⟩
  have ha := c.cold.mul_const ρ
  have hh := (c.log_small 1).mul_const (6*ρ)
  simp only [pow_one,zero_mul] at ha hh
  filter_upwards [c.cold.eventually_lt_const (by norm_num : (0:ℝ) < 1/16),
    ha.eventually_lt_const zero_lt_one,hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    (hv 1 zero_lt_one).eventually_lt_const (by linarith [muStar_lt_two] : muStar < 3)]
    with n hn hu ht hb
  exact ⟨hρ,scale_pos c.scale n,hn.le,hu.le,by linarith only [ht],hb.le⟩

namespace Trace

variable (h : Trace e t ρ)
include h

theorem limit : Tendsto t atTop (𝓝 0) := h.cold.mono_right nhdsWithin_le_nhds

theorem model_tendsto (hk : 0 < k) :
    Tendsto (fun n => (model (e n) (t n) ρ k - 1)/t n) atTop (𝓝 (π*muStar*k)) := by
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
  rw [show π*muStar*k=muStar*(π*k) by ring]
  exact (tendsto_add_atTop_iff_nat j).mp (g.pointwise hk)

open Transfer.Far in
theorem difference (hk : 0 < k) :
    Tendsto (fun n => (actual (e n) (t n) ρ k-model (e n) (t n) ρ k)/t n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv := (far_vanish k muStar).const_mul (1+diskC)
  rw [mul_zero] at hv
  obtain ⟨B,hB,hε'⟩ := ((eventually_gt_atTop 0).and (hv.eventually_lt_const hε)).exists
  have hu := ((((h.visible B hB).sub h.fixed).const_mul (4*Far.comparison (1/2) k B)).add
    (((h.visible B hB).div_const B).const_mul (farFactor k B))).const_mul (1+diskC)
  rw [sub_self,mul_zero,zero_add] at hu
  have ha := h.limit.mul_const ρ
  have hl := h.limit.sqrt.const_mul 2
  rw [zero_mul] at ha
  rw [sqrt_zero,mul_zero] at hl
  filter_upwards [h.window,ha.eventually_lt_const hB,hl.eventually_lt_const hk,
    (reach_at_top.comp h.cold).eventually (eventually_ge_atTop B),
    hu.eventually_lt_const hε'] with n hn h₁ h₂ h₃ h₄
  have ht := hn.positive
  have hh := hn.difference hk h₂.le (B:=B) ⟨h₁.le,h₃⟩
  rw [Far.mass_eq _ ht] at hh
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht]
  apply lt_of_le_of_lt _ h₄
  rw [div_le_iff₀ ht]
  exact hh.trans_eq (by ring)

theorem compact (k : ℝ) (hk : 0 < k) :
    Tendsto (fun n => (actual (e n) (t n) ρ k-1)/t n) atTop (𝓝 (π*muStar*k)) := by
  have hh := (h.difference hk).add (h.model_tendsto hk)
  rw [zero_add] at hh
  exact hh.congr' (.of_forall fun _ => by ring)

theorem small :
    Tendsto (fun n => Inner.low 2 (t n) (actual (e n) (t n) ρ)/(t n)^2) atTop (𝓝 0) := by
  have hh := (h.limit.sqrt.const_mul (64*π)).add (h.limit.const_mul (32*π))
  rw [sqrt_zero,mul_zero,mul_zero,zero_add] at hh
  refine tendsto_const_nhds.squeeze' hh ?_ ?_
  · filter_upwards [h.window] with n hn using div_nonneg hn.low.1 (sq_nonneg _)
  filter_upwards [h.window] with n hn using (div_le_iff₀ (sq_pos_of_pos hn.positive)).mpr hn.low.2

end Trace
end HawkingRadiation.FixedWall
