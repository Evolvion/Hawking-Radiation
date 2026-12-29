import HawkingRadiation.StabilityScore
import HawkingRadiation.SupportEqualityPair

/-! # Lapse and score convergence at contact -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation
open Support

open Stability

variable [Calibration] {e : ℕ → Exterior} {A μ ρ s : ℝ}

theorem ColdLimit.contact_pair (h : ColdLimit e atTop A μ) (he : slack frameL μ A = 0) :
    A = frameA ∧ μ = frameM :=
  h.support_contact frameL_mem he

private theorem score_at_inner (h : ColdLimit e atTop frameA frameM)
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 1 < a n) (ha' : Tendsto a atTop (𝓝 1))
    (hA : Tendsto (fun n => (e n).A (a n)) atTop (𝓝 frameA)) :
    Tendsto (fun n => (e n).score frameL (a n) ((e n).Z (a n))) atTop (𝓝 (log frameM)) := by
  have hh := (h.inner_score frameL_mem ha ha' hA).1
  have he : log frameM = log 2 + frameL * log frameA - K frameL (1/4) :=
    sub_eq_zero.mp (candidate_contact frameL)
  rwa [he]

private theorem separation (E : Exterior) {a : ℝ} (ha : 1 < a) :
    E.Separated frameL (1/100) a (101/100) := by
  intro r hr w hw _
  have hr₀ := ha.trans_le hr.1
  have hL : 1 ≤ E.L r w := (E.mass_ge_one hr₀.le).trans (le_add_of_nonneg_right
    (div_nonneg hw.1 (by linarith)))
  have hx : E.x r w ≤ 101/100 := (div_le_iff₀ (E.L_pos hr₀.le hw.1)).mpr
    (by linarith only [hL,hr.2])
  have hu := (X_mem frameL_mem (E.c_mem hr₀.le hw)).1
  have ht : E.x r w-X frameL (E.c r w) ≤ -1 := by linarith only [hu,hx]
  nlinarith only [ht,sq_nonneg (E.x r w-X frameL (E.c r w)+1)]

theorem ColdLimit.contact_score (h : ColdLimit e atTop frameA frameM) :
    Tendsto (fun n => scoreAt (e n) (101/100)) atTop (𝓝 (log frameM)) := by
  obtain ⟨a,ha,ha',hA⟩ := h.inner
  obtain ⟨b,hb,hM⟩ := h.outer
  have ht := score_at_inner h ha ha' hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht (hM.log frameM_pos.ne') ?_ ?_
  · filter_upwards [ha,ha'.eventually_lt_const (by norm_num : (1:ℝ)<101/100)] with n hi hu
    refine (e n).score_compare frameL_mem hi hu.le (feasible _ _) ?_
    intro w hw
    exact ((e n).score_increasing frameL_mem (by norm_num) (by norm_num)).monotoneOn
      hw (feasible _ _) hw.2
  filter_upwards [hb.eventually (eventually_ge_atTop 60),hM.eventually_lt_const
    (frameM_lt_two.trans (by norm_num : (2:ℝ)<3))] with n hn hm
  exact (e n).finite_support_sharp frameL_mem (by norm_num) (by linarith only [hn])
    (feasible _ _) hn hm.le

theorem ColdLimit.contact_log_fixed (h : ColdLimit e atTop frameA frameM) :
    Tendsto (fun n => log ((e n).A (101/100))) atTop (𝓝 (log frameA)) := by
  obtain ⟨a,ha,ha',hA⟩ := h.inner
  have ht := score_at_inner h ha ha' hA
  have hm := hA.log frameA_pos.ne'
  have hu := hm.add ((h.contact_score.sub ht).const_mul 100)
  rw [sub_self,mul_zero,add_zero] at hu
  have he := ha'.eventually_lt_const (by norm_num : (1:ℝ)<101/100)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hu ?_ ?_
  · filter_upwards [ha,he] with n hn hv
    exact log_le_log ((e n).A_pos hn.le)
      ((e n).lapse_mono hn.le (by norm_num : 1 ≤ (101/100:ℝ)) hv.le)
  filter_upwards [ha,he] with n hn hv
  have hh : (e n).tilted frameL (1/100) (a n) ((e n).Z (a n)) ≤
      (e n).tilted frameL (1/100) (101/100) ((e n).Z (101/100)) := by
    refine (e n).tilted_compare frameL_mem (by linarith [frameL_mem.1]) hn hv.le
      (separation (e n) hn) (feasible _ _) ?_
    intro w hw
    exact sub_le_sub (((e n).score_increasing frameL_mem (by norm_num)
      (by norm_num)).monotoneOn hw (feasible _ _) hw.2) le_rfl
  unfold Exterior.tilted at hh
  unfold scoreAt
  linarith only [hh]

theorem ColdLimit.contact_fixed (h : ColdLimit e atTop frameA frameM) :
    Tendsto (fun n => (e n).A (101/100)) atTop (𝓝 frameA) := by
  have hh := Real.continuous_exp.continuousAt.tendsto.comp h.contact_log_fixed
  rw [exp_log frameA_pos] at hh
  exact hh.congr' (.of_forall fun n => exp_log ((e n).A_pos (by norm_num)))

end HawkingRadiation
