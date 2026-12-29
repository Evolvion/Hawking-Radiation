import HawkingRadiation.SignOut

/-! # Propagation of a posteriori sign bounds over inward panels -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k r h e ε δ : ℝ} {C T : ℝ → Vec} {z : ℂ}

theorem OuterApprox.mono {A B : Vec} {ε' δ' : ℝ} (H : OuterApprox k r A B ε δ)
    (hε : ε ≤ ε') (hδ : δ ≤ δ') : OuterApprox k r A B ε' δ' := by
  obtain ⟨z,hz,h₁,h₂⟩ := H
  exact ⟨z,hz,h₁.trans hε,h₂.trans hδ⟩

/-- Rounding or a small jump at a join only affects the accumulated
budget through the two Euclidean jumps of the row and its variation. -/
theorem OuterApprox.recenter {A B U V : Vec} {ε' δ' : ℝ} (H : OuterApprox k r A B ε δ)
    (hk : 0 < k) (hr : 1 < r) (ha : N (A-U) ≤ ε') (hb : N (B-V) ≤ δ') :
    OuterApprox k r U V (ε+ε') (δ+2*δ') := by
  obtain ⟨z,hz,h₁,h₂⟩ := H
  refine ⟨z,hz,?_,?_⟩
  · rw [← sub_add_sub_cancel _ A]
    exact (N_triangle ..).trans (add_le_add h₁ ha)
  refine (abs_sub_le _ _ _).trans (add_le_add h₂ ((signed_change ..).trans ?_))
  rw [← dot_lsub,mul_comm (2:ℝ)]
  exact (dot_le ..).trans (mul_le_mul hb (actualY_bound hk hr) (N_nonneg _) ((N_nonneg _).trans hb))

theorem stepRhs_eq (k r h y : ℝ) (u : Vec) :
    stepRhs k r h y u = outRhs k (r+h*y) h u := by
  rw [stepRhs,outRhs,neg_mul,neg_div,neg_smul,sub_neg_eq_add]

private theorem outRhs_sub (k r h : ℝ) (u v : Vec) (z : ℂ) :
    z • outRhs k r h u - outRhs k r h v = outRhs k r h (z • u - v) := by
  ext1 <;> simp only [outRhs,J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Complex.real_smul] <;> ring

private theorem affine_deriv (r h x : ℝ) :
    HasDerivAt (fun y => r+h*y) h x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul h).const_add r

namespace Step

variable (H : Step k r h C T e)

include H

theorem nonneg : 0 ≤ e := by
  obtain ⟨u,hu,_⟩ := H.row (1/2) ⟨by norm_num,by norm_num⟩
  exact (N_nonneg _).trans hu

theorem at_closed {x : ℝ} (hx : x ≤ 1) : 1 < r+h*x :=
  radius_gt.trans_le (H.outside.trans (add_le_add_right
    (by simpa only [mul_one] using mul_le_mul_of_nonpos_left hx H.inward.le) _))

theorem at_open {x : ℝ} (hx : x < 1) : radius < r+h*x :=
  H.outside.trans_lt (add_lt_add_right
    (by simpa only [mul_one] using mul_lt_mul_of_neg_left hx H.inward) _)

/-- The homogeneous row is contractive in the numerical direction.
In particular the bound is independent of the Schwarzschild pole. -/
theorem row_error (h₀ : N (z • actualC k r-C 0) ≤ ε)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    N (z • actualC k (r+h*x)-C x) ≤ ε+e := by
  have hc : ContinuousOn (fun y => actualC k (r+h*y)) (Icc 0 x) :=
    fun y hy => (out_actual_deriv k (affine_deriv r h y)
      (H.at_closed (hy.2.trans hx.2))).continuousAt.continuousWithinAt
  have hh : Icc (0:ℝ) x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2
  have hd := residual_forward (v := fun y => z • actualC k (r+h*y)-C y)
    (E := fun y => e*y) hx.1 (((continuousOn_const (c := z)).smul hc).sub (H.contC.mono hh))
    ((continuousOn_const (c := e)).mul continuousOn_id)
  refine (hd ?_).trans ?_
  · intro y hy
    have hr := H.at_closed (hy.2.le.trans hx.2)
    obtain ⟨u,hu,hc'⟩ := H.row y ⟨hy.1,hy.2.trans_le hx.2⟩
    refine ⟨h*rate k (r+h*y),2*h/(r+h*y),0,-u,e,?_,?_,?_,by rwa [N_neg]⟩
    · have ha := ((out_actual_deriv k (affine_deriv r h y) hr).const_smul z).sub hc'
      rw [stepRhs_eq,← sub_sub,outRhs_sub,sub_eq_add_neg] at ha
      simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero]
      exact ha
    · simpa only [mul_one] using (hasDerivAt_id' y).const_mul e
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) H.inward.le) (zero_lt_one.trans hr).le
  simp only [mul_zero,add_zero,sub_zero]
  exact add_le_add h₀ (mul_le_of_le_one_right H.nonneg hx.2)

/-- The projected tangent only couples to the homogeneous row error.
It can be propagated without ever constructing an exact tangent wave. -/
theorem propagate (hk : 0 < k) (h₀ : OuterApprox k r (C 0) (T 0) ε δ) :
    OuterApprox k (r+h) (C 1) (T 1) (ε+e) (δ+2*(e+10*(ε+e))) := by
  obtain ⟨z,hz,hc,ht⟩ := h₀
  let R (y : ℝ) := r+h*y
  let S := outResidual k R T z
  have hm : ContinuousOn S (Icc 0 1) :=
    outResidual_cont hk (by fun_prop) (fun _ hx => H.at_closed hx.2) H.contT z
  have hd : |S 1-S 0| ≤ 2*(e+10*(ε+e))*(1-0) := by
    apply variation_bound zero_le_one hm
    intro x hx
    obtain ⟨u,hu,hu'⟩ := H.change x hx
    have he : HasDerivAt T (outRhs k (R x) h (T x) +
        outSource (h*coupling k (R x)) 0 (C x) + u) x := by
      rw [stepRhs_eq] at hu'
      simpa only [R,outSource,Complex.ofReal_zero,
        mul_zero,zero_smul,sub_zero] using hu'
    obtain ⟨b,hb,hb'⟩ := outResidual_deriv (affine_deriv r h x) (H.at_open hx.2) hk hz he
    refine ⟨b,hb,hb'.trans ?_⟩
    rw [abs_zero,add_zero,mul_comm (2:ℝ),add_comm e]
    have hn := H.row_error hc (Ioo_subset_Icc_self hx)
    have hε := (N_nonneg _).trans hn
    exact mul_le_mul (add_le_add (mul_le_mul (H.source x hx) hn (N_nonneg _) (by norm_num)) hu)
      (actualY_bound hk (H.at_closed hx.2.le)) (N_nonneg _)
      (add_nonneg (by positivity) H.nonneg)
  have he : |S 0| ≤ δ := by simpa only [S,outResidual,R,mul_zero,add_zero] using ht
  have hf := (abs_sub_le (S 1) (S 0) 0).trans (add_le_add hd (by rwa [sub_zero] : |S 0-0| ≤ δ))
  refine ⟨z,hz,?_,?_⟩
  · simpa only [mul_one] using H.row_error hc (right_mem_Icc.mpr zero_le_one)
  simpa only [sub_zero,mul_one,S,outResidual,R,add_comm δ] using hf

end Step

end HawkingRadiation.Response.Endpoint
