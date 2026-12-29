import HawkingRadiation.WaveCertFar

/-! # Outward asymptotic start error from a dephased residual -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

variable {v u Z α γ ε : ℝ} {m : ℝ → ℂ}

theorem farTrial_continuous (hm : Differentiable ℝ m) (hm' : Differentiable ℝ (deriv m))
    (Z α γ : ℝ) : Continuous (fun v => farTrialState Z α γ v m) := by
  have hc := hm.continuous
  have hc' := hm'.continuous
  unfold farTrialState farF
  fun_prop

theorem farTrial_deriv (hm : Differentiable ℝ m) (hm' : Differentiable ℝ (deriv m))
    (hv : 0 < v) (hz : 0 < Z) (hf : 0 < farF α γ v) :
    HasDerivAt (fun y => farTrialState Z α γ y m)
      (farRhs (-Z/(v^2*farF α γ v)) (v*farG α γ v/Z) (farTrialState Z α γ v m) +
        ((0,farRes Z α γ v m / Z) : Vec)) v := by
  have hd := ((((hasDerivAt_id' v).fun_pow 2).fun_mul
    (farF_deriv α γ v)).div_const Z).ofReal_comp
  have h₁ := Complex.ofReal_ne_zero.mpr hv.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hz.ne'
  have h₃ := Complex.ofReal_ne_zero.mpr hf.ne'
  refine ((hm v).hasDerivAt.prodMk (((hm v).hasDerivAt.const_mul Complex.I).fun_sub
    (hd.fun_mul (hm' v).hasDerivAt))).congr_deriv ?_
  ext1 <;> simp only [farTrialState,farRhs,J,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul,Complex.real_smul,farRes,farL,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] <;> push_cast <;> field_simp <;> ring_nf
  simp only [Complex.I_sq]
  ring

/-- A direct normalization bound. No numerical exponential appears. -/
theorem proj_far (u : Vec) (ρ p : ℝ) (hp : |p| ≤ 1/2) :
    proj u (farRhs ρ p u) ≤ 1/2 * N u^2 := by
  rw [farRhs,proj_add,proj_add,proj_smul,proj_J,
    show -Complex.I*(ρ:ℂ)=Complex.I*((-ρ:ℝ):ℂ) by push_cast; ring,
    proj_phase,mul_zero,zero_add,zero_add]
  have hu : N ((0,u.1):Vec) ≤ N u := by
    simpa using (N_le ((0,u.1):Vec)).trans (show ‖(0:ℂ)‖+‖u.1‖ ≤ N u by
      simpa only [norm_zero,zero_add] using N_fst u)
  refine (proj_le ..).trans ?_
  rw [N_smul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hp hu (N_nonneg _)
    (by norm_num)) (N_nonneg _)).trans_eq
  ring

theorem weighted_proj (u e : Vec) {ρ p : ℝ} (hp : |p| ≤ 1/2)
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) (he : N e ≤ ε) :
    proj (q • u) (q • (farRhs ρ p u + e) + (-(1/2:ℝ)) • u) ≤ N (q • u) * ε := by
  have hn := hq.1
  rw [proj_smul_left,proj_add,proj_smul,proj_smul,proj_self,proj_add,
    N_smul,abs_of_nonneg hn]
  have h₁ := (proj_le u e).trans (mul_le_mul_of_nonneg_left he (N_nonneg _))
  have h₃ : q * proj u (farRhs ρ p u) ≤ 1/2 * N u^2 := by
    exact (mul_le_mul_of_nonneg_left (proj_far u ρ p hp) hn).trans
      (mul_le_of_le_one_left (by positivity) hq.2)
  have h₄ : q * proj u e ≤ N u * ε :=
    (mul_le_mul_of_nonneg_left h₁ hn).trans
      (mul_le_of_le_one_left (mul_nonneg (N_nonneg _) ((N_nonneg _).trans he)) hq.2)
  rw [mul_assoc q (N u) ε]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₃,h₄]) hn

theorem far_error {X : ℝ → Vec} {ρ p : ℝ → ℝ}
    (hc : ContinuousOn X (Ioc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ ε ∧
      HasDerivAt X (farRhs (ρ x) (p x) (X x) + e) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |p x| ≤ 1/2)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    N (X v) ≤ 2*(N (X u) + ε*v) := by
  let q (x : ℝ) := 1-x/2
  have hq (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 1/2 ≤ q x ∧ q x ≤ 1 := by
    unfold q
    constructor <;> linarith only [hx.1,hx.2]
  have hqc : Continuous q := by unfold q; fun_prop
  have hm : Icc u v ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨hu.trans_le h.1,h.2.trans hv⟩
  have hε : 0 ≤ ε := by
    obtain ⟨e,he,_⟩ := hd (1/2) ⟨by norm_num,by norm_num⟩
    exact (N_nonneg e).trans he
  have h := N_forward (v := fun y => q y • X y) (E := fun y => ε*y) huv
    (hqc.continuousOn.smul (hc.mono hm)) ((continuousOn_const (c := ε)).mul continuousOn_id)
  have hfit : N (q v • X v) ≤ N (q u • X u) + (ε*v - ε*u) := by
    apply h
    intro x hx
    have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hu.trans hx.1,hx.2.trans_le hv⟩
    obtain ⟨e,he,hX⟩ := hd x hi
    have hq' : HasDerivAt q (-(1/2)) x := ((hasDerivAt_id' x).div_const 2).const_sub 1
    have hE : HasDerivAt (fun y => ε*y) ε x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul ε
    obtain ⟨hl,hu'⟩ := hq x (Ioo_subset_Icc_self hi)
    exact ⟨_,_,hq'.smul hX,hE,hε,weighted_proj _ _ (hp x hi) ⟨by linarith,hu'⟩ he⟩
  have hqu := hq u ⟨hu.le,huv.trans hv⟩
  have hqv := hq v ⟨hu.le.trans huv,hv⟩
  rw [N_smul,N_smul,abs_of_nonneg (by linarith only [hqu.1] : 0 ≤ q u),
    abs_of_nonneg (by linarith only [hqv.1] : 0 ≤ q v)] at hfit
  linarith only [hfit,mul_le_mul_of_nonneg_right hqu.2 (N_nonneg (X u)),
    mul_le_mul_of_nonneg_right hqv.1 (N_nonneg (X v)),mul_nonneg hε hu.le]

variable {g : ℝ → ℝ} {k t R : ℝ} {P : Solution g k (Ioi t)}

theorem exactFar_continuous (P : Solution g k (Ioi t)) (hg : Speed g t) (ht : 0 < t)
    (hk : 0 < k) (hR : 1 < R) : ContinuousOn (exactFar P R) (Ioc 0 1) :=
  fun _ hx => (exactFar_deriv_raw P hg ht hk hR hx).continuousAt.continuousWithinAt

theorem FarTrial.nonneg (h : FarTrial Z α γ m ε) : 0 ≤ ε :=
  (norm_nonneg _).trans (h.residual (1/2) ⟨by norm_num,by norm_num⟩)

theorem FarTrial.error (h : FarTrial (t*k*R) α γ m ε)
    (P : Solution g k (Ioi t)) (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (hR : 1 < R)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |x*farG α γ x/(t*k*R)| ≤ 1/2)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) (z : ℂ) :
    N (z • exactFar P R v - farTrialState (t*k*R) α γ v m) ≤
      2*(N (z • exactFar P R u - farTrialState (t*k*R) α γ u m) + ε/(t*k*R)*v) := by
  refine far_error (X := fun x => z • exactFar P R x - farTrialState (t*k*R) α γ x m)
    (ρ := fun x => -(t*k*R)/(x^2*farF α γ x))
    (((continuousOn_const (c := z)).smul (exactFar_continuous P hg ht hk hR)).sub
      (farTrial_continuous h.diff h.diff' (t*k*R) α γ).continuousOn)
    ?_ hp hu huv hv
  intro x hx
  have hh : 0 < farF α γ x := by
    rw [← hf x (Ioo_subset_Ioc_self hx)]
    exact hg.pos (radius ht ((one_lt_div hx.1).mpr (hx.2.trans hR)))
  have hz := mul_pos (mul_pos ht hk) (zero_lt_one.trans hR)
  have he := ((exactFar_deriv P hg ht hk hR hf hx).const_smul z).sub
    (farTrial_deriv h.diff h.diff' hx.1 hz hh)
  rw [← sub_sub,farRhs_sub,sub_eq_add_neg] at he
  refine ⟨-((0,farRes (t*k*R) α γ x m / (t*k*R:ℝ)) : Vec),?_,he⟩
  rw [N_neg]
  refine (N_le _).trans ?_
  simp only [norm_zero,zero_add,norm_div,Complex.norm_real,Real.norm_of_nonneg hz.le]
  exact div_le_div_of_nonneg_right (h.residual x hx) hz.le

theorem FarTrial.close (h : FarTrial (t*k*R) α γ m ε)
    (ho : Outgoing P) (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (hR : 1 < R)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |x*farG α γ x/(t*k*R)| ≤ 1/2)
    (hv : v ∈ Ioc (0:ℝ) 1) :
    Close (exactFar P R v) (farTrialState (t*k*R) α γ v m) (2*(ε/(t*k*R)*v)) := by
  have hc : Tendsto (fun u => farTrialState (t*k*R) α γ u m) (𝓝[>] (0:ℝ)) (𝓝 (free 1)) := by
    have h₀ : farTrialState (t*k*R) α γ 0 m = free 1 := by simp [farTrialState,free,h.start]
    rw [← h₀]
    exact (farTrial_continuous h.diff h.diff' (t*k*R) α γ).continuousWithinAt
  apply close_of_forall
  intro δ hδ
  have he := close_limit (fun _ => exactFar_close ho ht hR) hc (half_pos hδ)
  obtain ⟨u,⟨z,hz,hz'⟩,hu⟩ := (he.and (Ioo_mem_nhdsGT hv.1)).exists
  have hderr := h.error P hg ht hk hR hf hp hu.1 hu.2.le hv.2 z
  exact ⟨z,hz,by linarith only [hderr,hz']⟩

end HawkingRadiation.WaveCert
