import HawkingRadiation.LeadingModel
import HawkingRadiation.LeadingRigidity

/-! # Localizing the heat lower bound

A positive test can be supported inside any prescribed open interval.
One-sided localization to the right uses the monotonicity of the
physical heat curve. It gives the bound at every positive heat time.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading
open Heat Heat.Slab

namespace Probe

theorem localize {y v : ℝ} (hy : 0 < y) (hv : v < free y) :
    ∃ (q : Probe) (w : ℝ), 0 < w ∧ 0 < q.kernel w ∧
      ∀ u, q.kernel u ≠ 0 → y < u ∧ v < free u := by
  have hc := free_continuous.continuousAt (Ioi_mem_nhds hy)
  have he : ∀ᶠ u in 𝓝[>] y, y < u ∧ v < free u :=
    (show ∀ᶠ u in 𝓝[>] y, y < u from self_mem_nhdsWithin).and ((hc.eventually (lt_mem_nhds hv)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨w,hw,hv'⟩ := he.exists
  have hp := hy.trans hw
  let h : Step := ⟨log 2/w,div_pos (log_pos (by norm_num)) hp⟩
  let inv := fun p => -(log p)/h.val
  have hi (u : ℝ) : inv (exp (-(h.val*u))) = u := by
    unfold inv
    rw [log_exp,neg_neg,mul_div_cancel_left₀ _ h.property.ne']
  have hu : exp (-(h.val*w)) = 1/2 := by
    simp only [h, div_mul_cancel₀ _ hp.ne',exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]
  have hw' : inv (1/2) = w := by rw [← hu,hi]
  have ht : Tendsto inv (𝓝 (1/2)) (𝓝 w) := by
    rw [← hw']
    exact ((continuousAt_log (by norm_num : (1:ℝ)/2 ≠ 0)).neg.div_const _).tendsto
  have hf := (free_continuous.continuousAt (Ioi_mem_nhds hp)).tendsto.comp ht
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually_const_lt hw).and (hf.eventually_const_lt hv'))
  let c := max (1/8:ℝ) (1/4-ε^2)
  have cpos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have clt : c < 1/4 := max_lt (by norm_num) (by linarith [sq_pos_of_pos hε])
  let q : Probe := ⟨h,h,h,1,c,zero_lt_one,cpos⟩
  refine ⟨q,w,hp,?_,?_⟩
  · have hh : q.c < prob q.l q.h w := by
      change c < prob h h w
      rw [prob,hu]
      linarith
    exact mul_pos (mul_pos (lt_max_of_lt_left (sub_pos.mpr hh)) (exp_pos _))
      (damp_mem q.z hp).1
  intro u hn
  have hz : c < prob h h u := lt_of_not_ge (fun h' => hn (q.cutoff h'))
  unfold prob at hz
  have hd : dist (exp (-(h.val*u))) (1/2) < ε := by
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by linarith only [hz,
      show 1/4-ε^2 ≤ c from le_max_right _ _]) hε.le
  simpa only [Function.comp_apply,hi] using hδ hd

theorem mass_pos {q : Probe} {L U w : ℝ} (hs : q.Supported L U)
    (hw : 0 < w) (hp : 0 < q.kernel w) :
    0 < ∫ u in Icc L U, q.kernel u := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _
    (q.kernel_cont.integrableOn_Icc (a := L) (b := U) (μ := volume))).mpr
  · let S := Ioi (0:ℝ) ∩ q.kernel ⁻¹' Ioi 0
    have ho : IsOpen S := isOpen_Ioi.inter (isOpen_Ioi.preimage q.kernel_cont)
    refine lt_of_lt_of_le (ho.measure_pos volume ⟨w,hw,hp⟩) (measure_mono ?_)
    intro u hu
    have h : 0 < q.kernel u := hu.2
    exact ⟨h.ne',hs.2.2 _ hu.1 h.ne'⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact q.kernel_nonneg (hs.1.trans_le hu.1)


theorem limit {q : Probe} {D : ℕ → ℝ → ℝ}
    (hp : ∀ n k, 0 < k → 0 ≤ D n k) (hi : ∀ n, FinitePower (D n))
    (he : ∀ u, 0 < u → Tendsto (fun n => Heat.diagonal (D n) u) atTop (𝓝 (free u))) :
    Tendsto (fun n => q.apply (Heat.diagonal (D n))) atTop (𝓝 (q.apply free)) := by
  obtain ⟨L,U,hs⟩ := q.supported
  simp_rw [q.restrict hs]
  let C := free L + 1
  have hc := (he L hs.1).eventually_lt_const (show free L < C by unfold C; linarith)
  refine tendsto_integral_filter_of_dominated_convergence (fun u => q.kernel u*C)
    (Eventually.of_forall fun n => (q.integrable hs (diagonal_continuous (hi n))).1)
    ?_ (q.kernel_cont.integrableOn_Icc.mul_const _) ?_
  · filter_upwards [hc] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hu' := q.kernel_nonneg (hs.1.trans_le hu.1)
    rw [norm_eq_abs,abs_of_nonneg (mul_nonneg hu' (diagonal_nonneg (hp n) _))]
    exact mul_le_mul_of_nonneg_left ((diagonal_anti (hp n) (hi n) hs.1 hu.1).trans hn.le) hu'
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (he _ (hs.1.trans_le hu.1)).const_mul _

end Probe

theorem pointwise_floor {D : ℕ → ℝ → ℝ}
    (hp : ∀ n k, 0 < k → 0 ≤ D n k) (hi : ∀ n, FinitePower (D n))
    (h : ∀ q : Probe, Lower (fun n => q.apply (Heat.diagonal (D n))) (q.apply free))
    (y : ℝ) (hy : 0 < y) :
    Lower (fun n => Heat.diagonal (D n) y) (free y) := by
  intro r hr
  obtain ⟨v,hv,hv'⟩ := exists_between hr
  obtain ⟨q,w,hw,hq,hcut⟩ := Probe.localize hy hv'
  obtain ⟨L,U,hs⟩ := q.supported
  let m := ∫ u in Icc L U, q.kernel u
  have hm : 0 < m := Probe.mass_pos hs hw hq
  have h₀ : v*m ≤ q.apply free := by
    rw [q.restrict hs]
    unfold m
    rw [← integral_const_mul]
    apply setIntegral_mono_on (q.kernel_cont.integrableOn_Icc.const_mul _)
      (q.integrable hs free_continuous) measurableSet_Icc
    intro u hu
    by_cases hz : q.kernel u = 0
    · simp [hz]
    · rw [mul_comm v]
      exact mul_le_mul_of_nonneg_left (hcut _ hz).2.le (q.kernel_nonneg (hs.1.trans_le hu.1))
  filter_upwards [h q _ ((mul_lt_mul_of_pos_right hv hm).trans_le h₀)] with n hn
  by_contra! h'
  refine hn.not_ge ?_
  rw [q.restrict hs]
  unfold m
  rw [← integral_const_mul]
  apply setIntegral_mono_on (q.integrable hs (diagonal_continuous (hi n)))
    (q.kernel_cont.integrableOn_Icc.const_mul _) measurableSet_Icc
  intro u hu
  by_cases hz : q.kernel u = 0
  · simp [hz]
  · rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left
      ((diagonal_anti (hp n) (hi n) hy (hcut _ hz).1.le).trans h')
      (q.kernel_nonneg (hs.1.trans_le hu.1))

end HawkingRadiation.Leading
