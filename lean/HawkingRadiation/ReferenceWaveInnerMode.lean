import HawkingRadiation.ReferenceWaveInnerBoundary

/-! # The regularized transform of the remaining Fourier mode -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Inner
open HawkingRadiation.Finite

variable {A k s : ℝ}

theorem integral_mode (hs : 0 < s) (k : ℝ) :
    IntegrableOn (mode k) (Ioi s) ∧ (∫ x in Ioi s, mode k x) =
      -log (1-exp (-(4*π*s))) -
      ∫ v in Ioi (4*π*s), (1-cos (scaleRatio k*v))/(exp v-1) := by
  let f (v : ℝ) := Osc.unit v-(1-cos (scaleRatio k*v))/(exp v-1)
  have he (v : ℝ) : mode k v = 4*π*f (4*π*v) := by
    unfold f mode L Osc.scaled Osc.unit
    rw [show scaleRatio k*(4*π*v) = 2*k*v by unfold scaleRatio; field_simp; ring]
    ring
  have hp := mul_pos (show 0 < 4*π by positivity) hs
  obtain ⟨hi,hj⟩ := Osc.tail_mass hp
  have hc := (cosine_integrable (scaleRatio k)).mono_set (Ioi_subset_Ioi hp.le)
  constructor
  · have hh := (integrableOn_Ioi_comp_mul_left_iff f s (by positivity : 0 < 4*π)).mpr (hi.sub hc)
    exact (hh.const_mul _).congr (.of_forall fun x => (he x).symm)
  simp_rw [he]
  rw [integral_const_mul,← smul_eq_mul,integral_comp_mul_left_Ioi' _ _ (by positivity : 0 < 4*π)]
  unfold f
  rw [integral_sub hi hc,hj]
  rfl

theorem mode_limit (k : ℝ) :
    Tendsto (fun s => (∫ x in Ioi s, mode k x)-log (1/s)) (𝓝[>] (0:ℝ))
      (𝓝 (-log (4*π)-cosineSeries (scaleRatio k))) := by
  have ht := (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).const_mul (4*π)
  rw [mul_zero] at ht
  have hr : Tendsto (fun s : ℝ => 4*π*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos (by positivity : 0 < 4*π) hx
  have hc := (((cosine_integrable (scaleRatio k)).continuousWithinAt_Ici_primitive_Ioi.mono
    Ioi_subset_Ici_self).tendsto).comp hr
  rw [cosine_transform] at hc
  have hd := (((((hasDerivAt_id' (0:ℝ)).const_mul (4*π)).neg).exp).const_sub
    1).tendsto_slope_zero_right
  norm_num at hd
  apply ((((hd.log (by positivity)).neg).sub hc)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hv := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < 4*π*x)))
  rw [Function.comp_apply,integral_mode hx k |>.2,log_mul (inv_ne_zero hp.ne') hv.ne',one_div]
  ring

theorem integral_density (ha : 0 < s) (hs : s ≤ 1) (hA : 0 < A) (b : ℝ) (hk : 0 < k) :
    IntegrableOn (density1 A b k) (Ioi s) ∧
    (∫ x in Ioi s, density1 A b k x)-drift A b k*log (1/s) =
      (∫ x in s..1, density1 A b k x-drift A b k/x) + (∫ x in Ioi 1, density1 A b k x) := by
  have hc := ((density_cont A b k).mono (show Icc s 1 ⊆ Ioi 0 from
    fun _ hx => ha.trans_le hx.1)).intervalIntegrable_of_Icc hs (μ := volume)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hc
  have hj : IntegrableOn (density1 A b k) (Ioi s) := by
    simpa [Ioc_union_Ioi_eq_Ioi hs] using hi.union (far_int hA b hk)
  refine ⟨hj,?_⟩
  have hh : IntervalIntegrable (fun x => drift A b k/x) volume s 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hs
    intro x hx
    have hu := ha.trans_le hx.1
    fun_prop (disch := positivity)
  have hv : 0 ∉ uIcc s 1 := by rw [uIcc_of_le hs]; exact fun hx => ha.not_ge hx.1
  simp_rw [intervalIntegral.integral_sub hc hh,← intervalIntegral.integral_Ioi_sub_Ioi hj hs,
    div_eq_mul_inv (drift A b k),intervalIntegral.integral_const_mul,integral_inv hv]
  ring

theorem density_limit (hA : 0 < A) (b : ℝ) (hk : 0 < k) :
    Tendsto (fun s => (∫ x in Ioi s, density1 A b k x)-drift A b k*log (1/s)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ x in (0:ℝ)..1, density1 A b k x-drift A b k/x) +
        (∫ x in Ioi 1, density1 A b k x))) := by
  let f (x : ℝ) := density1 A b k x-drift A b k/x
  have hi := near_int A b hk
  have hc : ContinuousOn (fun s => ∫ x in (1:ℝ)..s, f x) (Icc 0 1) := by
    have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 1) (b := 0) (f := f) (by
        rw [uIcc_comm,uIcc_of_le zero_le_one]
        exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi))
    rwa [uIcc_comm,uIcc_of_le zero_le_one] at hh
  have ht := ((hc 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT zero_lt_one)).tendsto.neg
  rw [← intervalIntegral.integral_symm] at ht
  apply (ht.add_const _).congr'
  filter_upwards [self_mem_nhdsWithin,Icc_mem_nhdsGT zero_lt_one] with s hs hu
  rw [(integral_density hs hu.2 hA b hk).2,← intervalIntegral.integral_symm]

theorem fixed_coefficient (hA : 0 < A) (b : ℝ) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, density1 A b k x-drift A b k/x) +
      (∫ x in Ioi 1, density1 A b k x) =
    endpoint A k-initial A b k + drift A b k*(-log (4*π)-cosineSeries (scaleRatio k)) +
      8*k^2/A^2*(2*riccatiLimit (scaleRatio k)) := by
  obtain ⟨hi,he⟩ := integral_quad hk
  have ht := (hi.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).tendsto
  rw [he] at ht
  have hh := (((primitive_zero A b hk).const_sub (endpoint A k)).add
    ((mode_limit k).const_mul (drift A b k))).add (ht.const_mul (8*k^2/A^2))
  apply tendsto_nhds_unique (density_limit hA b hk)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,Icc_mem_nhdsGT zero_lt_one] with s hs hu
  have hp : 0 < s := hs
  have hu' := (integral_density hp hu.2 hA b hk).1
  have hv := (integral_mode hp k).1.const_mul (drift A b k)
  have hw := (hi.mono_set (Ioi_subset_Ioi hp.le)).const_mul (8*k^2/A^2)
  have hd := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => dprimitive (hp.trans_le hx) A b k) ((hu'.sub hv).sub hw) (primitive_top A b hk)
  erw [integral_sub (hu'.sub hv) hw] at hd
  simp only [Pi.sub_apply] at hd
  rw [integral_sub hu' hv,integral_const_mul,integral_const_mul] at hd
  rw [← hd]
  ring

end HawkingRadiation.ReferenceWave.Inner
