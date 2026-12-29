import HawkingRadiation.SignFarGeometry

/-! # A size bound for the initial tangent from its differential residual -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

namespace FarEnd

variable {v Z α γ a b ε δ : ℝ} {m u : ℝ → ℂ}

private theorem from_zero {X : ℝ → Vec} {ρ p : ℝ → ℝ}
    (hc : Continuous X) (h₀ : X 0 = 0)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ ε ∧
      HasDerivAt X (farRhs (ρ x) (p x) (X x) + e) x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |p x| ≤ 1/2)
    (hv : v ∈ Ioc (0:ℝ) 1) : N (X v) ≤ 2*(ε*v) := by
  have ht := (N_continuous.comp hc).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  rw [ContinuousWithinAt,Function.comp_apply,h₀,N_zero] at ht
  have hl := (ht.add_const (ε*v)).const_mul 2
  rw [zero_add] at hl
  apply ge_of_tendsto hl
  filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
  exact far_error hc.continuousOn hd hp hu.1 hu.2.le hv.2

private theorem component_N (z : ℂ) : N ((0,z) : Vec) ≤ ‖z‖ := by
  simpa only [norm_zero,zero_add] using N_le ((0,z) : Vec)

private theorem free_rhs (ρ p : ℝ) : farRhs ρ p (free 1) = ((0,p):Vec) := by
  ext1 <;> simp only [farRhs,J,free,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Complex.real_smul,smul_eq_mul] <;> push_cast <;> ring_nf
  simp [Complex.I_sq]

private theorem trial_free (hm : FarTrial Z α γ m ε) (he : ε ≤ 1) (hz : 32 ≤ Z)
    (hf : ∀ x ∈ Ioc (0:ℝ) 1, 0 < farF α γ x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |x*farG α γ x/Z| ≤ 1/2)
    (hv : v ∈ Ioc (0:ℝ) 1) :
    N (farTrialState Z α γ v m - free 1) ≤ 2*(1*v) := by
  have hZ : 0 < Z := by linarith
  apply from_zero (X := fun x => farTrialState Z α γ x m - free 1)
    (ρ := freq Z α γ) ((farTrial_continuous hm.diff hm.diff' Z α γ).sub continuous_const)
    (by simp [farTrialState,hm.start,free]) _ hp hv
  intro x hx
  let p := x*farG α γ x/Z
  have hd := (farTrial_deriv hm.diff hm.diff' hx.1 hZ (hf x (Ioo_subset_Ioc_self hx))).sub_const
    (free 1)
  have ht := farRhs_sub (freq Z α γ x) p (farTrialState Z α γ x m) (free 1) 1
  rw [one_smul,one_smul,free_rhs] at ht
  refine ⟨((0,p):Vec)+((0,farRes Z α γ x m/Z):Vec),?_,?_⟩
  · refine (N_triangle ..).trans ((add_le_add (component_N _) (component_N _)).trans ?_)
    rw [Complex.norm_real,Real.norm_eq_abs,norm_div,Complex.norm_real,Real.norm_of_nonneg hZ.le]
    have hb : ‖farRes Z α γ x m‖/Z ≤ 1/2 := by
      rw [div_le_iff₀ hZ]
      linarith only [hm.residual x hx,he,hz]
    unfold p
    linarith only [hp x hx,hb]
  rw [← ht,← add_assoc,sub_add_cancel]
  exact hd


private theorem reduced_deriv (hm' : Differentiable ℝ (deriv m))
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u))
    (hv : 0 < v) (hz : 0 < Z) (hf : 0 < farF α γ v) (a b : ℝ) :
    HasDerivAt (fun x => farTrialChange Z α γ a b x m u)
      (farRhs (freq Z α γ v) (v*farG α γ v/Z) (farTrialChange Z α γ a b v m u) +
        (outSource (source Z α γ a b v) (source Z α γ a b v) (farTrialState Z α γ v m) +
          ((0,(v*farG a b v/Z:ℝ)*m v):Vec) +
          ((0,(farRes Z α γ v u-farL (farChange a b v) (farG a b v) v m)/Z):Vec))) v := by
  have h₁ := Complex.ofReal_ne_zero.mpr hv.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hz.ne'
  have h₃ := Complex.ofReal_ne_zero.mpr hf.ne'
  have hA := (farF_deriv α γ v).ofReal_comp.fun_mul (hu' v).hasDerivAt
  have hB := (change_deriv a b v).ofReal_comp.fun_mul (hm' v).hasDerivAt
  have hC := (((hasDerivAt_id' v).fun_pow 2).div_const Z).ofReal_comp
  refine ((hu v).hasDerivAt.prodMk (((hu v).hasDerivAt.const_mul Complex.I).fun_sub
    (hC.fun_mul (hA.fun_add hB)))).congr_deriv ?_
  ext1 <;> simp only [farTrialChange,farTrialState,farRhs,J,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Complex.real_smul,farRes,
    farL,Nat.cast_ofNat,Nat.reduceSub,pow_one,freq,source,outSource] <;>
    push_cast <;> field_simp <;> ring_nf
  simp only [Complex.I_sq]
  ring


private theorem free_source (σ : ℝ) : outSource σ σ (free 1) = 0 := by
  ext1 <;> simp only [outSource,J,free,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_zero,Prod.snd_zero,Complex.real_smul,smul_eq_mul] <;> push_cast <;> ring_nf
  simp [Complex.I_sq]

private theorem trial_slope {σ : ℝ} (hv : 0 < v) (hs : |σ| ≤ 1/v)
    (ht : N (farTrialState Z α γ v m - free 1) ≤ 2*(1*v)) :
    N (outSource σ σ (farTrialState Z α γ v m)) ≤ 4 := by
  have he := outSource_bound σ σ (farTrialState Z α γ v m-free 1)
  rw [outSource_sub,free_source,sub_zero] at he
  refine he.trans ((mul_le_mul (add_le_add hs hs) ht (N_nonneg _) (by positivity)).trans_eq ?_)
  field_simp
  ring

private theorem trial_m (hv : v ≤ 1)
    (ht : N (farTrialState Z α γ v m - free 1) ≤ 2*(1*v)) : ‖m v‖ ≤ 3 := by
  have hs := (N_fst _).trans ht
  change ‖m v-1‖ ≤ _ at hs
  have hd := norm_le_norm_sub_add (m v) 1
  rw [norm_one] at hd
  linarith

private theorem trial_change (hm : FarTrial Z α γ m ε) (hu : FarTangent Z α γ a b m u δ)
    (he : ε ≤ 1) (hd : δ ≤ 1) (hz : 32 ≤ Z)
    (hf : ∀ x ∈ Ioc (0:ℝ) 1, 0 < farF α γ x)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |x*farG α γ x/Z| ≤ 1/2)
    (hq : ∀ x ∈ Ioo (0:ℝ) 1, |x*farG a b x/Z| ≤ 1/8)
    (hs : ∀ x ∈ Ioo (0:ℝ) 1, |source Z α γ a b x| ≤ 1/x) :
    N (farTrialChange Z α γ a b 1 m u) ≤ 10 := by
  have hZ : 0 < Z := by linarith
  have hc : Continuous (fun x => farTrialChange Z α γ a b x m u) := by
    have hc₁ := hu.diff.continuous
    have hc₂ := hu.diff'.continuous
    have hc₃ := hm.diff'.continuous
    unfold farTrialChange farF farChange
    fun_prop
  refine (from_zero (ε := 5) (ρ := freq Z α γ) hc
    (by ext1 <;> simp [farTrialChange,hu.start]) ?_ hp ⟨zero_lt_one,le_rfl⟩).trans (by norm_num)
  intro x hx
  have h := Ioo_subset_Ioc_self hx
  have ht := trial_free hm he hz hf hp h
  refine ⟨_,?_,reduced_deriv hm.diff' hu.diff hu.diff' hx.1 hZ (hf x h) a b⟩
  refine (N_triangle ..).trans ((add_le_add ((N_triangle ..).trans
    (add_le_add (trial_slope hx.1 (hs x hx) ht) (component_N _))) (component_N _)).trans ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,Complex.norm_real,Real.norm_of_nonneg hZ.le]
  have hr := hu.residual x hx
  replace hr := div_le_div_of_nonneg_right (hr.trans hd) hZ.le
  have hn := mul_le_mul (hq x hx) (trial_m hx.2.le ht) (norm_nonneg _) (by norm_num)
  have hl : 1/Z ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [hn,hr,hl]


private theorem convert_change (hZ : 0 < Z) (α γ a b : ℝ) (m u : ℝ → ℂ) :
    farRowChange Z α γ a b m u =
      convertRow (farF α γ 1) Z (farTrialChange Z α γ a b 1 m u) +
        (((farChange a b 1:ℂ)*m 1,0) : Vec) := by
  have hn := Complex.ofReal_ne_zero.mpr hZ.ne'
  ext1 <;> simp only [farRowChange,convertRow,farTrialChange,Prod.fst_add,Prod.snd_add,
    add_zero,one_pow]
  push_cast
  field_simp
  ring

private theorem variation_slope {R k : ℝ} (hR : 8 ≤ R) (hz : 32 ≤ scale*k*R)
    (hv : v ∈ Ioo (0:ℝ) 1) : |v*farG (tailA R) (tailB R) v/(scale*k*R)| ≤ 1/8 := by
  have hr := zero_lt_one.trans (large hR)
  have ha : |tailA R| ≤ 1 := by
    rw [tailA,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    norm_num [radius]
    linarith
  have hb : |tailB R| ≤ 1 := by
    rw [tailB,abs_div,abs_of_pos (by positivity : 0 < R^2),div_le_iff₀ (by positivity)]
    norm_num [radius]
    nlinarith
  have hZ : 0 < scale*k*R := by linarith
  have hv' : |v| ≤ 1 := by rw [abs_of_pos hv.1]; exact hv.2.le
  rw [abs_div,abs_of_pos hZ,div_le_iff₀ hZ,abs_mul,farG]
  refine (mul_le_of_le_one_left (abs_nonneg _) hv').trans ?_
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul hb hv' (abs_nonneg _) zero_le_one,ha,hz]

/-- Initial tangent size with no assumption on a trial polynomial
coefficient. The free wave belongs to the kernel of J-iI. -/
theorem far_size {R k : ℝ} (hR : 8 ≤ R) (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48)
    (hm : FarTrial (scale*k*R) (1/R) 0 m ε)
    (hu : FarTangent (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u δ)
    (he : ε ≤ 1) (hd : δ ≤ 1) :
    N (farRowChange (scale*k*R) (1/R) 0 (tailA R) (tailB R) m u) ≤ 980 := by
  have hs : 0 < scale*k*R := by linarith
  have h₁ : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  have hf := fun (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) => speed_pos hR hx
  have hp := fun (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) => potential_bound hR hz hx
  have ht := trial_change hm hu he hd hz hf hp (fun _ => variation_slope hR hz)
    (fun x hx => by
      have hh := Ioo_subset_Ioc_self hx
      rw [← source_eq k hR hh]
      exact coupling_bound hR hz hZ hh)
  have hh : |farF (1/R) 0 1| ≤ 1 := by
    rw [abs_of_pos (hf _ h₁)]
    exact (far_speed_bounds hR h₁).2
  rw [convert_change hs]
  refine (N_triangle ..).trans ((add_le_add ((N_convertRow hh hs.le _).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))) (N_le _)).trans ?_)
  simp only [norm_zero,add_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₄ := trial_m h₁.2 (trial_free hm he hz hf hp h₁)
  linarith only [hZ,mul_le_mul (jump_bound hR h₁) h₄ (norm_nonneg _) (by norm_num)]

end FarEnd

end HawkingRadiation.Response.Endpoint
