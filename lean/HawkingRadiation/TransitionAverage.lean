import HawkingRadiation.TransitionBudget

/-! # Averaging the exact radial identity over the Planck distribution -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

open Real
namespace Modes

variable (M : Modes g t) (N : Modes h t)

def mean (r : ℝ) := ∫ k in Ioi 0, M.atCut N k r * weight k

theorem mean_bound (hr : t < r) : |M.mean N r| ≤ thermalBudget t / √r := by
  have ht := M.start
  rw [mean,thermalBudget,← integral_div,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((weighted_integrable ht).div_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk)]
  exact (mul_le_mul_of_nonneg_right (M.atCut_bound N hk hr) (weight_pos hk).le).trans_eq
    (by ring)

theorem weighted_measurable (hr : t < r) :
    AEStronglyMeasurable (fun k => M.atCut N k r * weight k) (volume.restrict (Ioi 0)) := by
  have hc : ContinuousOn (fun k => M.atCut N k r) (Ioi 0) :=
    fun _ hk => (M.atCut_cont N hk hr).continuousWithinAt
  exact (hc.aestronglyMeasurable measurableSet_Ioi).mul weight_integrable.aestronglyMeasurable

theorem weighted_bound (hk : 0 < k) (hr : t < r) :
    ‖M.atCut N k r*weight k‖ ≤ budget t k*weight k/√t := by
  have ht := M.start
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk),mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((M.atCut_bound N hk hr).trans
    (div_le_div_of_nonneg_left (budget_pos ht hk).le (sqrt_pos.mpr ht)
      (sqrt_le_sqrt hr.le))) (weight_pos hk).le

theorem mean_continuous : ContinuousOn (M.mean N) (Ioi t) := by
  intro r hr
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := fun u k => M.atCut N k u*weight k)
    ?_ ?_ ((weighted_integrable M.start).div_const (√t)) ?_
  · filter_upwards [lt_mem_nhds (show t < r from hr)] with u hu using M.weighted_measurable N hu
  · filter_upwards [lt_mem_nhds (show t < r from hr)] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using M.weighted_bound N hk hu
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact ((response_continuous (M.out hk) (N.inc hk) M.start hk).continuousAt
      (isOpen_Ioi.mem_nhds hr)).mul continuousAt_const

theorem mean_majorant {z E : ℝ} (hr : t < r) (he : 0 ≤ E) (hz : |z| ≤ E / r) :
    |z * M.mean N r| ≤ E * thermalBudget t * decay r := by
  have hx := M.start.trans hr
  rw [abs_mul]
  refine (mul_le_mul hz (M.mean_bound N hr) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold decay
  ring

theorem joint_integrable {E : ℝ} (he : 0 ≤ E) (hd : ∀ x, t < x → |1/h x - 1/g x| ≤ E/x) :
    Integrable (Function.uncurry (fun k x => (1/h x - 1/g x)*M.atCut N k x*weight k))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi t))) := by
  have ht := M.start
  have hc : ContinuousOn (Function.uncurry (fun k x => (1/h x - 1/g x)*M.atCut N k x*weight k))
      ((Ioi (0:ℝ)) ×ˢ (Ioi t)) := by
    rintro ⟨k,x⟩ ⟨hk,hx⟩
    have hh := (continuousAt_const (y := (1:ℝ))).div (N.speed.diff hx).continuousAt (N.speed.pos hx).ne'
    have hg := (continuousAt_const (y := (1:ℝ))).div (M.speed.diff hx).continuousAt (M.speed.pos hx).ne'
    have hw : ContinuousAt weight k := by
      unfold weight Spectrum.p
      fun_prop (disch := exact (Spectrum.exp_sub_one_pos hk).ne')
    exact ((((hh.sub hg).comp (x := (k,x)) continuousAt_snd).mul
      (M.atCut_joint N hk hx)).mul (hw.comp continuousAt_fst)).continuousWithinAt
  refine Integrable.mono' ((weighted_integrable ht).integrable.mul_prod
    ((decay_integrable ht).const_mul E)) ?_ ?_
  · rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
  obtain ⟨k,r⟩ := z
  obtain ⟨hk,hr⟩ := hz
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,abs_of_pos (weight_pos hk)]
  exact (mul_le_mul_of_nonneg_right
    (response_majorant M.speed (M.out hk) (N.inc hk) ht hk hr he (hd r hr))
    (weight_pos hk).le).trans_eq (by ring)

end Modes
end HawkingRadiation.Response
