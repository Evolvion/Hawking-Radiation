import HawkingRadiation.SignFarGeometry

/-! # Control of the far-end matching data by Laurent residuals -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

namespace FarEnd

variable {k R v ε δ : ℝ} {m u : ℝ → ℂ} {z : ℂ}

private def phase (k R v : ℝ) : ℂ := Complex.exp (Complex.I * (farPhase (outer k) R v:ℂ))

private def C (k R : ℝ) (m : ℝ → ℂ) (v : ℝ) : Vec :=
  phase k R v • base (scale*k*R) (1/R) 0 m v

private def T (k R : ℝ) (m u : ℝ → ℂ) (v : ℝ) : Vec :=
  phase k R v • change (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u v

private abbrev Trial (k R : ℝ) (m : ℝ → ℂ) (ε : ℝ) :=
  FarTrial (scale*k*R) (1/R) 0 m ε

private abbrev Tangent (k R : ℝ) (m u : ℝ → ℂ) (δ : ℝ) :=
  FarTangent (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u δ

private theorem phase_norm (k R v : ℝ) : ‖phase k R v‖ = 1 := by
  simp [phase,Complex.norm_exp]

private theorem phase_one (k R : ℝ) : phase k R 1 = 1 := by simp [phase,farPhase]

private theorem phase_deriv (k : ℝ) (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (phase k R) (Complex.I*(freq (scale*k*R) (1/R) 0 v:ℂ)*phase k R v) v := by
  have hd := farPhase_deriv (outer k) (baseModes 1).speed scale_pos (large hR) hv
  rw [far_speed hR hv] at hd
  refine (hd.ofReal_comp.const_mul Complex.I).cexp.congr_deriv ?_
  unfold phase freq
  ring

private theorem row_eq (hk : 0 < k) (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    actualC k (R/v) = phase k R v •
      convertRow (farF (1/R) 0 v) (scale*k*R/v) (exactFar (outer k) R v) := by
  rw [← far_speed hR hv,mul_div_assoc,actualC,← convertRow_exact (outer k) hk,exactFar]
  have h : phase k R v * Complex.exp (-Complex.I * (farPhase (outer k) R v:ℂ)) = 1 := by
    rw [phase,← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
  ext1 <;> simp only [convertRow,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination (-((exteriorSpeed (scale*(R/v)):ℂ) * (reduced (outer k) (R/v)).1 -
      (scale*k*(R/v):ℝ) * (reduced (outer k) (R/v)).2)) * h
  · linear_combination (-(scale*k*(R/v):ℝ) * (reduced (outer k) (R/v)).1) * h

private theorem row_bound (hk : 0 < k) (hR : 8 ≤ R) (hz : 32 ≤ scale*k*R)
    (hm : Trial k R m ε) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v ∈ Ioc (0:ℝ) 1, N (z • actualC k (R/v) - C k R m v) ≤ 5*ε := by
  obtain ⟨z,hz',he⟩ := hm.close_uniform (P := outer k) ((baseModes 1).out hk)
    (baseModes 1).speed scale_pos hk (large hR) (fun _ => far_speed hR)
    (fun _ => potential_bound hR hz)
  refine ⟨z,hz',?_⟩
  intro v hv
  have hh := hv.1
  have hs : 0 < scale*k*R := by linarith
  have hf : |farF (1/R) 0 v| ≤ 1 := by
    rw [abs_of_pos (speed_pos hR hv)]
    exact (far_speed_bounds hR hv).2
  rw [C,row_eq hk hR hv,smul_comm z,← smul_sub,N_mul,phase_norm,one_mul,
    ← convert_base hv.1 hs]
  refine (convertRow_error hf (div_pos hs hh).le _ _ z).trans
    ((mul_le_mul_of_nonneg_left (he v hv) (by positivity)).trans ?_)
  have hε := hm.nonneg
  have ht := scale_pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hz hε, mul_le_of_le_one_left hε hv.2,hε]

private theorem path_deriv (R : ℝ) (hv : 0 < v) :
    HasDerivAt (fun x => R/x) (-R/v^2) v := by
  refine ((hasDerivAt_const _ R).div (hasDerivAt_id' v) hv.ne').congr_deriv ?_
  ring

private theorem T_deriv (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1)
    (hm : Trial k R m ε) (hu : Tangent k R m u δ) :
    HasDerivAt (T k R m u) (outRhs k (R/v) (-R/v^2) (T k R m u v) +
      outSource (-R/v^2*coupling k (R/v)) (-R/v^2*coupling k (R/v)) (C k R m v) +
      phase k R v • err (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u v) v := by
  have hr := zero_lt_one.trans (large hR)
  have hh := hv.1
  rw [outRhs,freq_eq k hR hv,source_eq k hR hv,show 2*(-R/v^2)/(R/v) = -2/v by field_simp]
  exact phased_deriv hm.diff hm.diff' hu.diff hu.diff' hv.1 (speed_pos hR hv)
    (phase_deriv k hR hv) _ _

/-- Multiplication by the inverse radius removes the pole in the
unphased trial tangent. This expression is continuous through v = 0. -/
private def scaledChange (Z α γ a b : ℝ) (m u : ℝ → ℂ) (v : ℝ) : Vec :=
  (v*((farF α γ v:ℂ)*(u v + v*deriv u v) + (farChange a b v:ℂ)*(m v + v*deriv m v)) -
    Complex.I*Z*u v, Z*u v)

private theorem scaled_eq (Z α γ a b : ℝ) (m u : ℝ → ℂ) (hv : 0 < v) :
    scaledChange Z α γ a b m u v = v • change Z α γ a b m u v := by
  have hn := Complex.ofReal_ne_zero.mpr hv.ne'
  ext1 <;> simp only [scaledChange,change,Prod.smul_fst,Prod.smul_snd,Complex.real_smul] <;>
    push_cast <;> field_simp

private theorem scaled_T_zero (hm : Trial k R m ε) (hu : Tangent k R m u δ) :
    Tendsto (fun v => v*N (T k R m u v)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let G := scaledChange (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u
  have hc : Continuous G := by
    have h₁ := hm.diff.continuous
    have h₂ := hm.diff'.continuous
    have h₃ := hu.diff.continuous
    have h₄ := hu.diff'.continuous
    unfold G scaledChange farF farChange
    fun_prop
  have h₀ : G 0 = 0 := by ext1 <;> simp [G,scaledChange,hu.start]
  have ht := (N_continuous.comp hc).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  rw [ContinuousWithinAt,Function.comp_apply,h₀,N_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [Function.comp_apply,show G x = x • change (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u x
    from scaled_eq _ _ _ _ _ _ _ hx,N_smul,abs_of_pos hx,T,N_mul,phase_norm,one_mul]

private theorem residual_zero (hk : 0 < k) (hw : scale*k ≤ 4) (hR : 8 ≤ R)
    (hz : 32 ≤ scale*k*R) (hm : Trial k R m ε) (hu : Tangent k R m u δ) (z : ℂ) :
    Tendsto (outResidual k (fun v => R/v) (T k R m u) z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun v => R/v) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (zero_lt_one.trans (large hR))
  have hl := (rightMoment_limit hk).comp ht
  have hr : Tendsto (fun v => signed (z*W k) (dot (T k R m u v) (actualY k (R/v))))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      (g := fun v => 4000*(v*N (T k R m u v)))
      _ (by simpa only [mul_zero] using (scaled_T_zero hm hu).const_mul 4000)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    refine (signed_bound ..).trans ((dot_le ..).trans ?_)
    exact (mul_le_mul_of_nonneg_left (column_bound hk hw hR hz (Ioo_subset_Ioc_self hv))
      (N_nonneg _)).trans_eq (by ring)
  unfold outResidual
  simpa only [sub_zero,Function.comp_def] using hl.sub hr

private theorem residual_cont (hk : 0 < k) (hR : 8 ≤ R)
    (hm : Trial k R m ε) (hu : Tangent k R m u δ) (z : ℂ) :
    ContinuousOn (outResidual k (fun v => R/v) (T k R m u) z) (Ioc 0 1) :=
  outResidual_cont hk (fun _ hx => (path_deriv R hx.1).continuousAt.continuousWithinAt)
    (fun _ hx => radius_gt.trans (beyond hR hx))
    (fun _ hx => (T_deriv hR hx hm hu).continuousAt.continuousWithinAt) z

private theorem residual_deriv (hk : 0 < k) (hw : scale*k ≤ 4) (hR : 8 ≤ R)
    (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48) (hm : Trial k R m ε)
    (hu : Tangent k R m u δ) (hz' : ‖z‖ = 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hc : N (z • actualC k (R/v) - C k R m v) ≤ 5*ε) :
    ∃ b : ℝ, HasDerivAt (outResidual k (fun v => R/v) (T k R m u) z) b v ∧
      |b| ≤ 4000*(10*ε+δ) := by
  have hh := hv.1
  have h := Ioo_subset_Ioc_self hv
  obtain ⟨b,hb,hb'⟩ := outResidual_deriv (path_deriv R hh) (beyond hR h) hk hz' (T_deriv hR h hm hu)
  have he := coupling_bound hR hz hZ h
  have hε := hm.nonneg
  have hδ := (norm_nonneg _).trans (hu.residual v hv)
  refine ⟨b,hb,hb'.trans ?_⟩
  rw [N_mul,phase_norm,one_mul]
  refine (mul_le_mul (add_le_add (mul_le_mul (add_le_add he he) hc (N_nonneg _)
    (by positivity)) (err_bound hu hv)) (column_bound hk hw hR hz h) (N_nonneg _)
    (by positivity)).trans_eq ?_
  field_simp
  ring

end FarEnd

open FarEnd

/-- Outgoing matching data at any permitted large radius R. The phase
is fixed across the free interval. No value of the logarithmically
divergent far phase at infinity is assumed. -/
theorem far_approx {k R ε δ : ℝ} {m u : ℝ → ℂ}
    (hk : 0 < k) (hw : scale*k ≤ 4) (hR : 8 ≤ R)
    (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48)
    (hm : FarTrial (scale*k*R) (1/R) 0 m ε)
    (hu : FarTangent (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u δ) :
    OuterApprox k R (farRow (scale*k*R) (1/R) 0 m)
      (farRowChange (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u) (5*ε) (4000*(10*ε+δ)) := by
  obtain ⟨z,hz',hc⟩ := row_bound hk hR hz hm
  refine ⟨z,hz',?_,?_⟩
  · have hh := hc 1 ⟨zero_lt_one,le_rfl⟩
    rwa [C,phase_one,one_smul,base_one,div_one] at hh
  have hh := variation_from_zero (residual_zero hk hw hR hz hm hu z) (residual_cont hk hR hm hu z)
    (fun v hv => residual_deriv hk hw hR hz hZ hm hu hz' hv (hc _ (Ioo_subset_Ioc_self hv)))
  rwa [outResidual,T,phase_one,one_smul,change_one,div_one] at hh

end HawkingRadiation.Response.Endpoint
