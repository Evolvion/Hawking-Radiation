import HawkingRadiation.SignOut
import HawkingRadiation.SignUniform

/-! # Paired residual at the incoming singular end -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k v ε δ : ℝ} {V U : ℝ → Vec} {z : ℂ}

private def coreRadius (v : ℝ) : ℝ := 1+v/10000

private theorem coreRadius_deriv (v : ℝ) : HasDerivAt coreRadius (1/10000) v :=
  ((hasDerivAt_id' v).div_const 10000).const_add 1

private theorem coreRadius_pos (hv : 0 < v) : 1 < coreRadius v :=
  lt_add_of_pos_right _ (by positivity)

private theorem coreRadius_le (hv : v ≤ 1) : coreRadius v ≤ radius := by
  unfold coreRadius radius
  linarith

private theorem coreRadius_one : coreRadius 1 = radius := by norm_num [coreRadius,radius]

private theorem core_speed (v : ℝ) (hv : 0 < v) :
    exteriorSpeed (scale*(1+v/10000)) = coreSpeed 10000 1 1 v := by
  rw [schwarzschild_speed,coreSpeed]
  field_simp
  ring

private theorem core_rate (k : ℝ) (hv : 0 < v) :
    1/10000 * rate k (coreRadius v) = scale*k/v + scale*k/10000 := by
  unfold rate coreRadius
  rw [show 1-1/(1+v/10000) = v/(10000+v) by field_simp; ring]
  field_simp

private theorem core_turn (k : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    coupling k (coreRadius v) = scale*k := by
  have hn : coreRadius v < radius := by unfold coreRadius radius; linarith [hv.2]
  rw [coupling,tangent,schwarzschild_tangent (coreRadius_pos hv.1) radius_gt,ite_eq_left hn,mul_one]

/-- Rotate the row by the phase opposite to that removed from the column. -/
private def coreOpp (k v : ℝ) : Vec :=
  Complex.exp (-(Complex.I * (scale*k*Real.log v:ℝ))) • actualC k (coreRadius v)

private theorem coreOpp_one (k : ℝ) : coreOpp k 1 = actualC k radius := by
  simp [coreOpp,coreRadius_one]

private theorem coreOpp_bound (hk : 0 < k) (hw : scale*k ≤ 4) (hv : v ∈ Ioc (0:ℝ) 1) :
    N (coreOpp k v) ≤ 600 := by
  rw [coreOpp,N_mul,show ‖Complex.exp (-(Complex.I * (scale*k*Real.log v:ℝ)))‖ = 1 by
    simp [Complex.norm_exp],one_mul]
  exact actualC_bound hk hw (coreRadius_pos hv.1) (coreRadius_le hv.2)

private def oppRhs (ρ w v : ℝ) (u : Vec) : Vec :=
  ρ • J u + (2/(10000+v)) • D u - (Complex.I*(w/v:ℝ)) • u

private theorem coreOpp_deriv (k : ℝ) (hv : 0 < v) :
    HasDerivAt (coreOpp k)
      (oppRhs (scale*k/v+scale*k/10000) (scale*k) v (coreOpp k v)) v := by
  have hp := ((Real.hasDerivAt_log hv.ne').const_mul (scale*k)).ofReal_comp.const_mul Complex.I
  have hd := out_actual_deriv k (coreRadius_deriv v) (coreRadius_pos hv)
  rw [outRhs,core_rate k hv,show 2*(1/10000)/coreRadius v = 2/(10000+v) by
    unfold coreRadius; field_simp] at hd
  refine (hp.neg.cexp.smul hd).congr_deriv ?_
  ext1 <;> simp only [coreOpp,oppRhs,J,D,Function.comp_apply,Pi.neg_apply,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smul_eq_mul,Complex.real_smul] <;>
    push_cast <;> ring

private theorem core_pair (ρ w v : ℝ) (C U V e : Vec) :
    dot (oppRhs ρ w v C) U +
      dot C (coreRhs ρ w 10000 v U + (w/10000) • J V + e) =
      dot C ((w/10000) • J V + e) := by
  simp only [oppRhs,coreRhs,dot,J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Complex.real_smul]
  push_cast
  ring

private theorem core_drive (k : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (z : ℂ) :
    dot (coreOpp k v) ((scale*k/10000) • J (z • exactCore (inner k) (scale*k) 10000 v)) =
      z * ((1/10000:ℝ) * drive k (coreRadius v)) := by
  rw [drive,core_turn k hv,coreOpp,dot_lmul,exactCore]
  simp only [dot,J,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,smul_eq_mul,
    actualY,coreRadius,Complex.exp_neg]
  push_cast
  field_simp

private def coreResidual (k : ℝ) (U : ℝ → Vec) (z : ℂ) (v : ℝ) :=
  leftMoment k (coreRadius v) - signed (z*W k) (dot (coreOpp k v) (U v))

private theorem coreResidual_zero (hk : 0 < k) (hw : scale*k ≤ 4)
    (hu : CoreTangent (scale*k) 10000 V U δ) (z : ℂ) :
    Tendsto (coreResidual k U z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousOn (leftMoment k ∘ coreRadius) (Icc 0 1) :=
    (leftMoment_cont hk radius).comp (fun x _ => (coreRadius_deriv x).continuousAt.continuousWithinAt)
      (fun x hx => ⟨le_add_of_nonneg_right (div_nonneg hx.1 (by norm_num)),coreRadius_le hx.2⟩)
  have he : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] (0:ℝ) :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
  have hl := (hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left he
  rw [Function.comp_apply,show coreRadius 0 = 1 by norm_num [coreRadius],leftMoment_zero] at hl
  have ht := ((N_continuous.comp_continuousOn hu.cont) 0
    (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left he
  rw [Function.comp_apply,hu.start,N_zero] at ht
  have hr : Tendsto (fun v => signed (z*W k) (dot (coreOpp k v) (U v)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      (g := fun v => 600*N (U v)) _ (by simpa only [mul_zero,Function.comp_apply] using ht.const_mul 600)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    exact (signed_bound ..).trans ((dot_le ..).trans (mul_le_mul_of_nonneg_right
      (coreOpp_bound hk hw (Ioo_subset_Ioc_self hv)) (N_nonneg _)))
  unfold coreResidual
  simpa only [sub_zero,Function.comp_def] using hl.sub hr

private theorem coreResidual_cont (hk : 0 < k)
    (hu : CoreTangent (scale*k) 10000 V U δ) (z : ℂ) :
    ContinuousOn (coreResidual k U z) (Ioc 0 1) := by
  have hc : ContinuousOn (leftMoment k ∘ coreRadius) (Ioc 0 1) := fun x hx =>
    (leftMoment_contAt hk (coreRadius_pos hx.1)).comp_continuousWithinAt
      (coreRadius_deriv x).continuousAt.continuousWithinAt
  have hh : ContinuousOn (coreOpp k) (Ioc 0 1) := fun _ hx =>
    (coreOpp_deriv k hx.1).continuousAt.continuousWithinAt
  exact hc.sub ((signed_cont _).comp_continuousOn (dot_cont hh (hu.cont.mono Ioc_subset_Icc_self)))

private theorem coreResidual_deriv (hk : 0 < k) (hw : scale*k ≤ 4)
    (hu : CoreTangent (scale*k) 10000 V U δ) (hz : ‖z‖ = 1)
    (hv : v ∈ Ioo (0:ℝ) 1) (he : N (z • exactCore (inner k) (scale*k) 10000 v - V v) ≤ ε) :
    ∃ b : ℝ, HasDerivAt (coreResidual k U z) b v ∧ |b| ≤ 600*(ε/2500+δ) := by
  have hn : coreRadius v < radius := by unfold coreRadius radius; linarith [hv.2]
  have hl := (leftMoment_deriv hk (coreRadius_pos hv.1) hn.ne).scomp v (coreRadius_deriv v)
  obtain ⟨e,he',hu'⟩ := hu.residual v hv
  have hr := signed_deriv (z*W k) (dot_deriv (coreOpp_deriv k hv.1) hu')
  rw [core_pair] at hr
  have hd := hl.fun_sub hr
  refine ⟨_,hd,?_⟩
  rw [smul_eq_mul,← signed_rmul,← signed_phase hz,← core_drive k hv z,
    ← signed_sub,← dot_rsub,← sub_sub,← smul_sub]
  have hJ (u w : Vec) : J u-J w = J (u-w) := by
    ext1 <;> simp [J,sub_eq_add_neg,add_comm]
  rw [hJ]
  refine (signed_bound ..).trans ((dot_le ..).trans (mul_le_mul
    (coreOpp_bound hk hw (Ioo_subset_Ioc_self hv)) ((N_sub ..).trans
      (add_le_add ?_ he')) (N_nonneg _) (by norm_num)))
  have ht := mul_pos scale_pos hk
  rw [N_smul,N_J,abs_of_pos (by positivity)]
  exact (mul_le_mul (show scale*k/10000 ≤ 1/2500 by linarith only [hw]) he
    (N_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Incoming matching data from the normalized residuals. The initial
phase is obtained by compactness, with no phase data at the horizon. -/
theorem core_approx (hk : 0 < k) (hw : scale*k ≤ 4)
    (hc : CoreTrial (scale*k) 10000 1 1 V ε) (hu : CoreTangent (scale*k) 10000 V U δ) :
    InnerApprox k (V 1) (U 1) ε (600*(ε/2500+δ)) := by
  have hh : CoreTrial (scale*k/1) 10000 1 1 V ε := by rwa [div_one]
  obtain ⟨z,hz,he⟩ := hh.close_uniform (Q := inner k) ((baseModes 1).inc hk)
    scale_pos (by norm_num) zero_lt_one zero_lt_one (fun v hv => core_speed v hv.1)
  rw [div_one] at he
  refine ⟨z,hz,?_,?_⟩
  · have hn := he 1 ⟨zero_lt_one,le_rfl⟩
    rw [exactCore,show (1:ℝ)+1/10000 = radius from coreRadius_one] at hn
    simpa only [Real.log_one,mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_smul,mul_one] using hn
  have hv := variation_from_zero (coreResidual_zero hk hw hu z) (coreResidual_cont hk hu z)
    (fun v hv => coreResidual_deriv hk hw hu hz hv ((he v (Ioo_subset_Ioc_self hv)).trans
      (mul_le_of_le_one_right hc.nonneg hv.2.le)))
  rwa [coreResidual,coreOpp_one,coreRadius_one] at hv

theorem InnerApprox.mono {Y A : Vec} {ε' δ' : ℝ} (H : InnerApprox k Y A ε δ)
    (hε : ε ≤ ε') (hδ : δ ≤ δ') : InnerApprox k Y A ε' δ' := by
  obtain ⟨z,hz,h₁,h₂⟩ := H
  exact ⟨z,hz,h₁.trans hε,h₂.trans hδ⟩

/-- Add any rounding losses at the incoming end. -/
theorem InnerApprox.recenter {Y A X B : Vec} {ε' δ' : ℝ} (H : InnerApprox k Y A ε δ)
    (hk : 0 < k) (hw : scale*k ≤ 4) (ha : N (Y-X) ≤ ε') (hb : N (A-B) ≤ δ') :
    InnerApprox k X B (ε+ε') (δ+600*δ') := by
  obtain ⟨z,hz,h₁,h₂⟩ := H
  refine ⟨z,hz,?_,?_⟩
  · rw [← sub_add_sub_cancel _ Y]
    exact (N_triangle ..).trans (add_le_add h₁ ha)
  refine (abs_sub_le _ _ _).trans (add_le_add h₂ ((signed_change ..).trans ?_))
  rw [← dot_rsub]
  exact (dot_le ..).trans (mul_le_mul (actualC_bound hk hw radius_gt le_rfl) hb
    (N_nonneg _) (by norm_num))

end HawkingRadiation.Response.Endpoint
