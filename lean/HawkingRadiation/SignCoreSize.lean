import HawkingRadiation.SignCore

/-! # Bounds for the two trial columns at the matching radius -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k ε δ v : ℝ} {V U : ℝ → Vec}

theorem core_size (h : CoreTrial (scale*k) 10000 1 1 V ε)
    (he : ε ≤ 1) (hv : v ∈ Icc (0:ℝ) 1) : N (V v) ≤ 3 := by
  have hc := h.cont.mono (Icc_subset_Icc_right hv.2)
  refine (residual_forward (E := fun x => ε*x) hv.1 hc
      ((continuousOn_const (c := ε)).mul continuousOn_id) ?_).trans ?_
  · intro x hx
    obtain ⟨e,he',hh⟩ := h.residual x ⟨hx.1,hx.2.trans_le hv.2⟩
    refine ⟨coreRate (scale*k) 10000 1 1 x,-2/(10000+x),scale*k/x,e,ε,hh,?_,?_,he'⟩
    · simpa only [mul_one] using (hasDerivAt_id' x).const_mul ε
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith only [hx.1])
  have ht : N (V 0) ≤ 2 := by
    rw [h.start]
    exact (N_le _).trans (by norm_num [free])
  linarith only [ht,he,mul_le_of_le_one_right h.nonneg hv.2]

theorem core_tangent_size (hk : 0 < k) (hw : scale*k ≤ 4)
    (h : CoreTrial (scale*k) 10000 1 1 V ε)
    (hu : CoreTangent (scale*k) 10000 V U δ) (he : ε ≤ 1) (hd : δ ≤ 1) :
    N (U 1) ≤ 2 := by
  refine (residual_forward (E := fun x => 2*x) zero_le_one hu.cont
      ((continuousOn_const (c := (2:ℝ))).mul continuousOn_id) ?_).trans ?_
  · intro x hx
    obtain ⟨e,he',hh⟩ := hu.residual x hx
    rw [add_assoc (coreRhs ..)] at hh
    refine ⟨scale*k/x+scale*k/10000,-2/(10000+x),scale*k/x,
      (scale*k/10000) • J (V x)+e,2,hh,?_,?_,?_⟩
    · simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith only [hx.1])
    refine (N_triangle ..).trans ?_
    have ht := mul_pos scale_pos hk
    rw [N_smul,N_J,abs_of_pos (by positivity)]
    nlinarith only [mul_le_mul hw (core_size h he (Ioo_subset_Icc_self hx))
      (N_nonneg _) (by norm_num),hd,he']
  norm_num [hu.start]

end HawkingRadiation.Response.Endpoint
