import HawkingRadiation.FreedomShellBudget
import HawkingRadiation.FreedomShellSphere
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Continuity of total luminosity as the shell recedes -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

open Angular HawkingRadiation.Uniform

namespace Escape
variable {e : Exterior} {E : ℕ → Exterior} {R α : ℕ → ℝ}
  (h : Escape e E R α)
include h

lemma scale_limit : Tendsto (fun n => horizonScale (E n)) atTop (𝓝 (horizonScale e)) := by
  have hh := h.normal.mul_const (horizonScale e)
  rw [one_mul] at hh
  exact hh.congr fun n => (h.inside n).scale.symm

lemma uniform_budget : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ j,
    ‖∫ k in Ioi 0, emission (E n) j k‖ ≤ C*majorant j := by
  obtain ⟨a,b,ha,hb,hc⟩ := Green.shell_growth e
  have ha' : 0 < a/4 := by positivity
  have hu := (Control.continuity (horizonScale_pos e) ha' hb).tendsto.comp h.scale_limit
  refine ⟨3*(Control.constant (horizonScale e) (a/4) b+1),?_⟩
  filter_upwards [h.normal.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    hu.eventually_lt_const (lt_add_one _)] with n hn hm
  intro j
  have ht := Control.emission_budget ha' hb (Control.barrier (h.inside n) hn.le ha hc) j
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun _ hk => ht.pos _ hk))]
  exact ht.bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.le (by norm_num))
    (by unfold majorant; positivity))

omit h in
private lemma fixed_bound {E : Exterior} {k t : ℝ} (ht : 0 < t)
    (ht' : t ≤ horizonScale E) (hk : 0 < k) (l : ℕ) :
    ‖D (spectrum E) l (horizonScale E*k)*weight k‖ ≤
      Control.pref t * (1+(t*k)^2)⁻¹ := by
  have hw := horizonScale_pos E
  obtain ⟨hh,hg⟩ := transmission_range E l (mul_pos hw hk)
  have hp := weight_pos hk
  have hu : t ≤ 1 := by
    refine ht'.trans ?_
    rw [horizonScale,div_le_one (by positivity)]
    linarith [E.temperature.2,pi_gt_three]
  rw [D,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,← div_eq_mul_inv,add_comm]
  refine le_trans ?_ (Control.planck_div ht hu hk)
  exact div_le_div₀ hp.le (mul_le_of_le_one_left hp.le hg) (by positivity) (by gcongr)

theorem sphere :
    Tendsto (fun n => luminosity (exteriorSpectrum (E n))) atTop
      (𝓝 (luminosity (exteriorSpectrum e))) := by
  let t := horizonScale e/2
  have ht : 0 < t := half_pos (horizonScale_pos e)
  simp_rw [luminosity_integral]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (exteriorSpectrum_integrable (E n)).aestronglyMeasurable) ?_
    (((integrable_inv_one_add_mul_sq ht.ne').const_mul (Control.pref t)).integrableOn) ?_
  · filter_upwards [h.scale_limit.eventually_const_lt (half_lt_self (horizonScale_pos e))] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Sphere.agreement (E n) hk]
    exact fixed_bound ht hn.le hk 0
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simp_rw [Sphere.agreement _ hk]
    exact (h.fixed_mode 0 hk).mul_const _

lemma one_order (j : ℕ) :
    Tendsto (fun n => ∫ k in Ioi 0, emission (E n) j k) atTop
      (𝓝 (∫ k in Ioi 0, emission e j k)) := by
  let t := horizonScale e/2
  have ht : 0 < t := half_pos (horizonScale_pos e)
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun n => (emission_measurable (E n) j).aestronglyMeasurable) ?_
    ((((integrable_inv_one_add_mul_sq ht.ne').const_mul (Control.pref t)).const_mul
      (2*(j+1:ℝ)+1)).integrableOn) ?_
  · filter_upwards [h.scale_limit.eventually_const_lt (half_lt_self (horizonScale_pos e))] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [emission,term,mul_assoc,norm_mul,Real.norm_of_nonneg (by positivity :
      0 ≤ 2*(j+1:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (fixed_bound ht hn.le hk _) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact ((h.fixed_mode (j+1) hk).const_mul _).mul_const _

theorem total : Tendsto (fun n => power (E n)) atTop (𝓝 (power e)) := by
  obtain ⟨C,hC⟩ := h.uniform_budget
  simp_rw [power_series]
  exact h.sphere.add (tendsto_tsum_of_dominated_convergence (summable_majorant.mul_left C)
    (fun j => h.one_order j) hC)

end Escape
end HawkingRadiation.Freedom
