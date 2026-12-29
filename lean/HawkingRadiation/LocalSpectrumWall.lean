import HawkingRadiation.OutgoingLimit
import HawkingRadiation.ReferenceWaveRate

/-! # The reflecting contribution at a moving frequency

The tail radius B is fixed while the temperature tends to zero.
Both comparison factors are continuous in k near every positive
limit frequency. Only after that limit is B sent to infinity.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
namespace FixedWall
open Transfer ReferenceWave.Outer

variable {e : Exterior} {t ρ k : ℝ}

theorem Window.model_error (h : Window e t ρ) (hk : 0 < k) :
    |(model e t ρ k-1)/t - model e t ρ k*(e.Mg ρ)*(π*k)| ≤
      2*(3*((t*ρ)*ReferenceWave.Outer.error k+4*k^2*((t*ρ)*log (1/(t*ρ))))+k^2*(t*ρ^2)) := by
  have hc := model_mass h.positive h.cut h.mass
  obtain ⟨sol⟩ := hc.wall k hk
  have hd : ReferenceWave.Outer.Cut sol.w (t*ρ) := ⟨hk,hc.mass,hc.inside,hc.gap,sol.reflecting⟩
  have hp := sol.outgoing.N_pos hc.mass hk hc.inside
  have hn := Schwarzschild.density_le_two sol.reflecting sol.outgoing hc.mass hc.inside hc.gap hk
  have ht := h.positive
  have he := Schwarzschild.density_identity sol.reflecting sol.outgoing hc.mass hc.inside
    (by linarith only [hc.gap,hc.mass]) hk ht (M := e.Mg ρ) rfl
  have hm := zero_lt_one.trans_le ((e.mass_ge_one h.large.le).trans (e.M_le_Mg h.large.le))
  rw [← sol.density,he,show (t*ρ)^2/t = t*ρ^2 by field_simp, mul_assoc (sol.ψ.N _),
    ← mul_sub,sub_right_comm,← mul_sub,abs_mul,abs_of_pos hp]
  refine mul_le_mul hn ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num)
  rw [abs_mul,abs_of_pos hm,abs_of_nonneg (show 0 ≤ k^2*(t*ρ^2) by positivity)]
  exact add_le_add (mul_le_mul h.mass ((hd.cost_error h.inside).trans_eq (by ring))
    (abs_nonneg _) (by norm_num)) le_rfl

namespace Trace

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} (h : Trace e t ρ)

include h

theorem model_moving (hu : Tendsto u atTop (𝓝 k)) (hk : 0 < k) :
    Tendsto (fun n => (model (e n) (t n) ρ (u n)-1)/t n)
      atTop (𝓝 (π*muStar*k)) := by
  have ha : Tendsto (fun n => t n*ρ) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_mul] using h.limit.mul_const ρ
    filter_upwards [h.window] with n hn using mul_pos hn.positive hn.pos
  have ha' := (tendsto_nhdsWithin_iff.mp ha).1
  have hf : Continuous ReferenceWave.Outer.first := by
    unfold ReferenceWave.Outer.first
    fun_prop
  have hn : Tendsto (fun n => model (e n) (t n) ρ (u n)) atTop (𝓝 1) := by
    have hh := (ha'.mul (hf.continuousAt.tendsto.comp hu)).const_mul 2
    rw [zero_mul,mul_zero] at hh
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [h.window,hu.eventually_const_lt hk] with n hw hk'
    have hc := model_mass hw.positive hw.cut hw.mass
    obtain ⟨sol⟩ := hc.wall _ hk'
    have hd : ReferenceWave.Outer.Cut sol.w (t n*ρ) := ⟨hk',hc.mass,hc.inside,hc.gap,sol.reflecting⟩
    rw [Real.norm_eq_abs,← sol.density]
    exact hd.density_error sol.outgoing hw.inside
  have hh : Continuous ReferenceWave.Outer.error := by unfold ReferenceWave.Outer.error bounded force; fun_prop
  have hl := (ReferenceWave.log_power 1).comp ha
  have hc := (((ha'.mul (hh.continuousAt.tendsto.comp hu)).add
    (((hu.pow 2).const_mul 4).mul hl)).const_mul 3).add
      ((hu.pow 2).mul (h.limit.mul_const (ρ^2)))
  have hb := hc.const_mul 2
  simp only [Function.comp_apply,pow_one,zero_mul,mul_zero,add_zero] at hb
  have he := (hn.mul h.fixed).mul (hu.const_mul π)
  rw [show 1*muStar*(π*k) = π*muStar*k by ring] at he
  have h₁ := he.sub hb
  have h₂ := he.add hb
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply h₁.squeeze' h₂ <;>
    filter_upwards [h.window,hu.eventually_const_lt hk] with n hw hk'
  · exact sub_le_comm.mpr (by linarith only [(abs_le.mp (hw.model_error hk')).1])
  exact sub_le_iff_le_add'.mp (abs_le.mp (hw.model_error hk')).2

open Transfer.Far in
theorem difference_moving (hu : Tendsto u atTop (𝓝 k)) (hk : 0 < k) :
    Tendsto (fun n => (actual (e n) (t n) ρ (u n)-model (e n) (t n) ρ (u n))/t n)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv := (far_vanish k muStar).const_mul (1+diskC)
  rw [mul_zero] at hv
  obtain ⟨B,hB,hε'⟩ := ((eventually_gt_atTop 0).and (hv.eventually_lt_const hε)).exists
  have hc : ContinuousAt (fun x => Far.comparison (1/2) x B) k := by
    unfold Far.comparison Far.driveBound
    fun_prop (disch := positivity)
  have hf : ContinuousAt (fun x => farFactor x B) k := by
    unfold farFactor
    fun_prop (disch := positivity)
  have he := ((((hc.tendsto.comp hu).const_mul 4).mul ((h.visible B hB).sub h.fixed)).add
    ((hf.tendsto.comp hu).mul ((h.visible B hB).div_const B))).const_mul (1+diskC)
  simp only [Function.comp_apply,sub_self,mul_zero,zero_add] at he
  have ha := h.limit.mul_const ρ
  have hl := h.limit.sqrt.const_mul 2
  rw [zero_mul] at ha
  rw [sqrt_zero,mul_zero] at hl
  filter_upwards [h.window,ha.eventually_lt_const hB,hl.eventually_lt hu hk,
    (reach_at_top.comp h.cold).eventually (eventually_ge_atTop B),
    he.eventually_lt_const hε',hu.eventually_const_lt hk] with n hn h₁ h₂ h₃ h₄ hk'
  have ht := hn.positive
  have hh := hn.difference hk' h₂.le (B:=B) ⟨h₁.le,h₃⟩
  rw [Far.mass_eq _ ht] at hh
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht]
  apply lt_of_le_of_lt _ h₄
  rw [div_le_iff₀ ht]
  exact hh.trans_eq (by ring)

theorem moving (hu : Tendsto u atTop (𝓝 k)) (hk : 0 < k) :
    Tendsto (fun n => (actual (e n) (t n) ρ (u n)-1)/t n)
      atTop (𝓝 (π*muStar*k)) := by
  have hh := (h.difference_moving hu hk).add (h.model_moving hu hk)
  rw [zero_add] at hh
  exact hh.congr' (.of_forall fun _ => by ring)

end Trace
end FixedWall

end HawkingRadiation
