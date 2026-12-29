import HawkingRadiation.WaveCertEnds

/-! # Residual bounds for the incoming Frobenius polynomial -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

variable {g : ℝ → ℝ} {β n a τ k t v ε : ℝ} {Q : Solution g k (Ioi t)}

def exactCore (Q : Solution g k (Ioi t)) (β n v : ℝ) : Vec :=
  Complex.exp (Complex.I * (β*log v:ℝ)) • col Q (1+v/n)

theorem exactCore_deriv_raw (Q : Solution g k (Ioi t)) (ht : 0 < t)
    (hn : 0 < n) (hv : 0 < v) (β : ℝ) :
    HasDerivAt (exactCore Q β n)
      (coreRhs (t*k/g (t*(1+v/n))/n) β n v (exactCore Q β n v)) v := by
  have hr : 1 < 1+v/n := lt_add_of_pos_right _ (div_pos hv hn)
  have he := ((Real.hasDerivAt_log hv.ne').const_mul β).ofReal_comp.const_mul Complex.I
  have hd := (col_deriv Q ht hr).scomp v (((hasDerivAt_id' v).div_const n).const_add 1)
  have h₁ := Complex.ofReal_ne_zero.mpr hn.ne'
  have h₃ := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne'
  have h₄ := Complex.ofReal_ne_zero.mpr (add_pos hn hv).ne'
  push_cast at h₃ h₄
  have heq : (1:ℂ)/n*(2/(1+v/n)) = 2/((n:ℂ)+v) := by
    field_simp
  refine (he.cexp.smul hd).congr_deriv ?_
  ext1 <;> simp only [coreRhs,exactCore,J,D,Function.comp_apply,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,smul_eq_mul,Complex.real_smul] <;> push_cast
  · ring
  · simp only [div_eq_mul_inv] at heq ⊢
    linear_combination Complex.exp (Complex.I * (↑β * ↑(Real.log v))) *
      (col Q (1+v*n⁻¹)).2 * (-heq)

theorem exactCore_close (hi : Incoming Q) (ht : 0 < t) (hn : 0 < n) (β : ℝ) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), Close (exactCore Q β n v) (free (-1)) ε := by
  have hr : Tendsto (fun v => 1+v/n) (𝓝[>] (0:ℝ)) (𝓝[>] (1:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,zero_div,add_zero] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) (((tendsto_id (x := 𝓝 (0:ℝ))).div_const n).const_add 1))
    filter_upwards [self_mem_nhdsWithin] with x hx using
      lt_add_of_pos_right (1:ℝ) (div_pos hx hn)
  filter_upwards [hr.eventually (close_col hi ht hε)] with v h
  exact h.rotate (by simp [Complex.norm_exp])

def coreSpeed (n a τ v : ℝ) := v*(τ*n+a*v)/(n+v)^2

theorem coreRate_eq (hn : 0 < n) (ha : 0 < a) (hτ : 0 < τ) (hv : 0 < v) (w : ℝ) :
    w / coreSpeed n a τ v / n = coreRate (w/τ) n a τ v := by
  unfold coreSpeed coreRate
  field_simp
  ring

theorem exactCore_deriv (Q : Solution g k (Ioi t)) (ht : 0 < t)
    (hn : 0 < n) (ha : 0 < a) (hτ : 0 < τ) (hv : 0 < v)
    (hg : g (t*(1+v/n)) = coreSpeed n a τ v) :
    HasDerivAt (exactCore Q (t*k/τ) n)
      (coreRhs (coreRate (t*k/τ) n a τ v) (t*k/τ) n v (exactCore Q (t*k/τ) n v)) v := by
  have hd := exactCore_deriv_raw Q ht hn hv (t*k/τ)
  rwa [hg,coreRate_eq hn ha hτ hv] at hd

theorem coreRhs_sub (ρ β n v : ℝ) (u w : Vec) (z : ℂ) :
    z • coreRhs ρ β n v u - coreRhs ρ β n v w =
      coreRhs ρ β n v (z • u - w) := by
  ext1 <;> simp only [coreRhs,J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Complex.real_smul] <;> ring

/-- Norm growth of the discrepancy, with no factor from the rotation rate
or its horizon pole. The unit phase chosen at any positive join stays fixed. -/
theorem core_error {X V : ℝ → Vec} {ρ : ℝ → ℝ}
    (hd : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivAt X (coreRhs (ρ x) β n x (X x)) x)
    (hc : ContinuousOn V (Icc 0 1))
    (hv' : ∀ x ∈ Ioo (0:ℝ) 1, ∃ e, N e ≤ ε ∧
      HasDerivAt V (coreRhs (ρ x) β n x (V x) + e) x)
    (hn : 0 < n) {u : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) (z : ℂ) :
    N (z • X v - V v) ≤ N (z • X u - V u) + (ε*v - ε*u) := by
  have hm : Icc u v ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨hu.trans_le h.1,h.2.trans hv⟩
  have hh : ContinuousOn X (Icc u v) :=
    fun x hx => (hd x (hm hx)).continuousAt.continuousWithinAt
  refine residual_forward (v := fun y => z • X y - V y) (E := fun y => ε*y) huv
    (((continuousOn_const (c := z)).smul hh).sub (hc.mono (hm.trans Ioc_subset_Icc_self)))
    ((continuousOn_const (c := ε)).mul continuousOn_id) ?_
  intro x hx
  have he := hm (Ioo_subset_Icc_self hx)
  obtain ⟨e,he',hv'⟩ := hv' x ⟨he.1,hx.2.trans_le hv⟩
  refine ⟨ρ x,-2/(n+x),β/x,-e,ε,?_,?_,?_,by rwa [N_neg]⟩
  · have hh' := ((hd x he).const_smul z).sub hv'
    rw [← sub_sub,coreRhs_sub,sub_eq_add_neg] at hh'
    exact hh'
  · simpa only [mul_one] using (hasDerivAt_id' x).const_mul ε
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (add_pos hn he.1).le

theorem CoreTrial.nonneg {V : ℝ → Vec} (h : CoreTrial β n a τ V ε) : 0 ≤ ε := by
  obtain ⟨e,he,_⟩ := h.residual (1/2) ⟨by norm_num,by norm_num⟩
  exact (N_nonneg e).trans he

theorem CoreTrial.close {V : ℝ → Vec} (h : CoreTrial (t*k/τ) n a τ V ε)
    (hi : Incoming Q) (ht : 0 < t) (hn : 0 < n) (ha : 0 < a) (hτ : 0 < τ)
    (hg : ∀ v ∈ Ioc (0:ℝ) 1, g (t*(1+v/n)) = coreSpeed n a τ v)
    (hv : v ∈ Ioc (0:ℝ) 1) : Close (col Q (1+v/n)) (V v) (ε*v) := by
  have hc : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (free (-1))) := by
    rw [← h.start]
    exact (h.cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  apply close_of_forall
  intro δ hδ
  have he := close_limit (fun _ => exactCore_close hi ht hn (t*k/τ)) hc hδ
  obtain ⟨u,⟨z,hz,hz'⟩,hu⟩ := (he.and (Ioo_mem_nhdsGT hv.1)).exists
  have hderr := core_error
    (fun x hx => exactCore_deriv Q ht hn ha hτ hx.1 (hg x hx)) h.cont h.residual
    hn hu.1 hu.2.le hv.2 z
  refine ⟨z * Complex.exp (Complex.I * (t*k/τ*log v:ℝ)),by simp [hz,Complex.norm_exp],?_⟩
  rw [mul_smul]
  change N (z • exactCore Q (t*k/τ) n v - V v) ≤ ε*v+δ
  linarith only [hderr,hz',mul_nonneg h.nonneg hu.1.le]

end HawkingRadiation.WaveCert
