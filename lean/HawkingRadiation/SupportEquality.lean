import HawkingRadiation.SupportEqualityEndpoint

/-! # Every supporting equality eventually satisfies the stability estimates -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation
open Support

open Stability

variable [Calibration] {e : ℕ → Exterior} {A μ ρ s : ℝ}

theorem ColdLimit.contact_log_mass (h : ColdLimit e atTop frameA frameM) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => log ((e n).Mg ρ)) atTop (𝓝 (log frameM)) := by
  obtain ⟨R,hR,hm⟩ := h.outer
  have hr : 1 ≤ ρ := by linarith
  have hu : ∀ᶠ n in atTop, (e n).Mg ρ ≤ (e n).Mg (R n) := by
    filter_upwards [hR.eventually (eventually_ge_atTop ρ)] with n hn
    exact (e n).optical_mass_mono hr (hr.trans hn) hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.contact_score (hm.log frameM_pos.ne') ?_ ?_
  · filter_upwards [hu,hm.eventually_lt_const (frameM_lt_two.trans
      (by norm_num : (2:ℝ)<3))] with n hn ht
    exact (e n).finite_support_sharp frameL_mem (by norm_num) (by linarith only [hρ])
      (feasible _ _) hρ (hn.trans ht.le)
  filter_upwards [hu] with n hn
  exact log_le_log (zero_lt_one.trans_le (((e n).mass_ge_one hr).trans
    ((e n).M_le_Mg hr))) hn

theorem ColdLimit.contact_fixed_mass (h : ColdLimit e atTop frameA frameM) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => (e n).Mg ρ) atTop (𝓝 frameM) := by
  have hh := Real.continuous_exp.continuousAt.tendsto.comp (h.contact_log_mass hρ)
  have hr : 1 ≤ ρ := by linarith
  rw [exp_log frameM_pos] at hh
  exact hh.congr' (.of_forall fun n => exp_log
    (zero_lt_one.trans_le (((e n).mass_ge_one hr).trans ((e n).M_le_Mg hr))))

theorem ColdLimit.contact_near (h : ColdLimit e atTop frameA frameM)
    (hρ : 60 ≤ ρ) (hs : Small s) : ∀ᶠ n in atTop, Near (e n) ρ s := by
  have hm := h.contact_log_mass hρ
  have hg := hm.sub h.contact_score
  have ho := (hm.sub_const (log frameM)).abs
  have hi := (h.contact_log_fixed.sub_const (log frameA)).abs
  rw [sub_self] at hg
  rw [sub_self,abs_zero] at ho hi
  have hp := hs.pos
  have ht := (h.contact_fixed_mass hρ).eventually_lt_const
    (frameM_lt_two.trans (by norm_num : (2:ℝ)<3))
  filter_upwards [ht,hg.eventually_lt_const (by positivity : 0 < s^8),
    hi.eventually_lt_const (by positivity : 0 < s^4),
    ho.eventually_lt_const (by positivity : 0 < s^4)] with n hn hh hi' ho'
  exact ⟨hs,hρ,hn.le,hh.le,hi'.le,ho'.le⟩

end HawkingRadiation
