import HawkingRadiation.TransitionFrequency

/-! # Joint continuity of the normalized response -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

namespace Modes
variable (M : Modes g t)

def rate (g : ℝ → ℝ) (k r : ℝ) (z : ℂ) :=
  (1-z^2)/(r:ℂ)+2*Complex.I*((k/g r:ℝ):ℂ)*z

theorem q_deriv (hk : 0 < k) (hr : t < r) :
    HasDerivAt (M.q k) (rate g k r (M.q k r)) r := by
  have ht := M.start
  have hn := norm_pos_iff.mp (ht.trans_le (inner_size (M.inc hk) ht hr).1)
  have he := Complex.ofReal_ne_zero.mpr (ht.trans hr).ne'
  refine ((rightWave_deriv (M.inner k) ht.le hr).div
    (leftWave_deriv (M.inner k) ht.le hr) hn).congr_deriv ?_
  unfold rate q innerRatio
  field_simp
  ring

theorem p_deriv (hk : 0 < k) (hr : t < r) :
    HasDerivAt (M.p k) (rate g (-k) r (M.p k r)) r := by
  have ht := M.start
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le (outer_size (M.out hk) ht hr))
  have he := Complex.ofReal_ne_zero.mpr (ht.trans hr).ne'
  refine ((leftWave_deriv (M.outer k) ht.le hr).div
    (rightWave_deriv (M.outer k) ht.le hr) hn).congr_deriv ?_
  unfold rate p outerRatio
  rw [neg_div,Complex.ofReal_neg]
  field_simp
  ring

private theorem rate_le {s u : ℝ} {z : ℂ} (hx : 0 < r) (hz : ‖z‖ < 1)
    (hu : |s| = u) (hp : 0 < g r) : ‖rate g s r z‖ ≤ 2/r+2*u/g r := by
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
    refine div_le_div_of_nonneg_right ((norm_sub_le ..).trans ?_) hx.le
    rw [norm_one,norm_pow]
    nlinarith [norm_nonneg z]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_div,hu,abs_of_pos hp,show ‖(2:ℂ)‖ = 2 by norm_num,mul_one,← mul_div_assoc]
  have hp' : 0 ≤ u := hu ▸ abs_nonneg s
  exact mul_le_of_le_one_right (by positivity) hz.le

theorem spatial_bound (hk : 0 < k) (hr : t < r) :
    ∃ C : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 (k,r),
      ‖M.p z.1 z.2 - M.p z.1 r‖ ≤ C*‖z.2-r‖ ∧
      ‖M.q z.1 z.2 - M.q z.1 r‖ ≤ C*‖z.2-r‖ := by
  obtain ⟨a,hta,ha⟩ := exists_between hr
  let b := r+1
  have hb : r < b := by unfold b; linarith
  have hc : ContinuousOn (fun x => 2/x+2*(k+1)/g x) (Icc a b) := by
    intro x hx
    have hu := hta.trans_le hx.1
    exact ((continuousAt_const.div continuousAt_id (M.start.trans hu).ne').add
      (continuousAt_const.div (M.speed.diff hu).continuousAt
        (M.speed.pos hu).ne')).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C,?_⟩
  have hf : Tendsto Prod.fst (𝓝 (k,r)) (𝓝 k) := continuous_fst.continuousAt
  have hs : Tendsto Prod.snd (𝓝 (k,r)) (𝓝 r) := continuous_snd.continuousAt
  filter_upwards [hf (Ioo_mem_nhds hk (lt_add_one k)),hs (Ioo_mem_nhds ha hb)] with z hz hx
  have hu : 0 < z.1 := hz.1
  have hd {x : ℝ} (h : x ∈ Icc a b) {s : ℝ} {v : ℂ} (hv : ‖v‖ < 1) (he : |s| = z.1) :
      ‖rate g s x v‖ ≤ C := by
    have ht := hta.trans_le h.1
    refine (rate_le (M.start.trans ht) hv he (M.speed.pos ht)).trans ?_
    have hl := (le_abs_self _).trans (hC x h)
    exact (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_lt hz.2) (by norm_num : (0:ℝ) ≤ 2))
      (M.speed.pos ht).le)).trans hl
  constructor
  · exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x h => (M.p_deriv hu (hta.trans_le h.1)).hasDerivWithinAt)
      (fun x h => hd h (outer_lt (M.out hu) M.start (hta.trans_le h.1))
        (by rw [abs_neg,abs_of_pos hu])) ⟨ha.le,hb.le⟩ (Ioo_subset_Icc_self hx)
  · exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x h => (M.q_deriv hu (hta.trans_le h.1)).hasDerivWithinAt)
      (fun x h => hd h (inner_lt (M.inc hu) M.start (hta.trans_le h.1))
        (abs_of_pos hu)) ⟨ha.le,hb.le⟩ (Ioo_subset_Icc_self hx)

theorem atCut_joint (N : Modes h t) (hk : 0 < k) (hr : t < r) :
    ContinuousAt (Function.uncurry (M.atCut N)) (k,r) := by
  obtain ⟨C,hC⟩ := M.spatial_bound hk hr
  obtain ⟨B,hB⟩ := N.spatial_bound hk hr
  have hf : Tendsto Prod.fst (𝓝 (k,r)) (𝓝 k) := continuous_fst.continuousAt
  have hs : Tendsto Prod.snd (𝓝 (k,r)) (𝓝 r) := continuous_snd.continuousAt
  have hj (c : ℝ) : Tendsto (fun z : ℝ × ℝ => c*‖z.2-r‖) (𝓝 (k,r)) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using ((hs.sub_const r).norm.const_mul c)
  have hp : Tendsto (fun z : ℝ × ℝ => M.p z.1 z.2) (𝓝 (k,r)) (𝓝 (M.p k r)) := by
    apply ((M.p_cont hk hr).tendsto.comp hf).congr_dist
    simp only [Function.comp_apply,dist_eq_norm]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hC.mono fun _ h => (norm_sub_rev ..).le.trans h.1) (hj C)
  have hq : Tendsto (fun z : ℝ × ℝ => N.q z.1 z.2) (𝓝 (k,r)) (𝓝 (N.q k r)) := by
    apply ((N.q_cont hk hr).tendsto.comp hf).congr_dist
    simp only [Function.comp_apply,dist_eq_norm]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hB.mono fun _ h => (norm_sub_rev ..).le.trans h.2) (hj B)
  exact kernel_limit M.start hk (outer_lt (M.out hk) M.start hr)
    (inner_lt (N.inc hk) M.start hr) hf hp hq

end Modes
end HawkingRadiation.Response
