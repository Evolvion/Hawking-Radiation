import HawkingRadiation.SignStepBound

/-! # Uniform size control for the trial row and its variation -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k r h e ε δ : ℝ} {C T : ℝ → Vec}

/-- A rational primitive majorizing the absolute phase variation on
the inward leg. It telescopes over arbitrarily many radial panels. -/
def travel (k r : ℝ) := 1 + scale*k/10000*(3/(r-1)-r)

theorem travel_range (hk : 0 < k) (hw : scale*k ≤ 4) (hr : radius ≤ r)
    (hz : scale*k*r ≤ 48) : 0 ≤ travel k r ∧ travel k r ≤ 13 := by
  have hp := sub_pos.mpr (radius_gt.trans_le hr)
  have ht := mul_pos scale_pos hk
  have hv : 3/(r-1) ≤ 30000 := by
    rw [div_le_iff₀ hp]
    unfold radius at hr
    linarith
  unfold travel
  constructor
  · linarith only [hz,mul_nonneg ht.le (show 0 ≤ 3/(r-1) by positivity)]
  have hs := mul_le_mul_of_nonneg_left hv ht.le
  linarith only [hs,hw,mul_nonneg ht.le (zero_lt_one.trans (radius_gt.trans_le hr)).le]

private def travelRate (k r h : ℝ) := -h*(scale*k)/10000*(3/(r-1)^2+1)

private theorem travel_deriv (k r h x : ℝ) (hr : 1 < r+h*x) :
    HasDerivAt (fun y => travel k (r+h*y)) (travelRate k (r+h*x) h) x := by
  have ha : HasDerivAt (fun y => r+h*y) h x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul h).const_add r
  have hd := (hasDerivAt_const _ (3:ℝ)).fun_div (ha.sub_const 1) (sub_pos.mpr hr).ne'
  refine (((hd.fun_sub ha).const_mul (scale*k/10000)).const_add 1).congr_deriv ?_
  unfold travelRate
  ring

private theorem travel_majorant (hk : 0 < k) (hr : radius < r) (hh : h < 0) :
    |h*coupling k r| ≤ travelRate k r h := by
  have hp := sub_pos.mpr (radius_gt.trans hr)
  have ht := mul_pos scale_pos hk
  rw [coupling,abs_mul,abs_mul,abs_of_neg hh,abs_of_pos ht,travelRate,
    show -h*(scale*k)/10000*(3/(r-1)^2+1) =
      -h*(scale*k*(1/10000*(3/(r-1)^2+1))) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ht.le) (neg_pos.mpr hh).le
  rw [tangent,schwarzschild_tangent (radius_gt.trans hr) radius_gt,ite_eq_right hr.not_gt,
    abs_mul,abs_of_pos (sub_pos.mpr radius_gt),show radius-1 = 1/10000 by norm_num [radius]]
  refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans ?_) (by norm_num)
  rw [abs_of_pos (by positivity : 0 < (1+4*(1/10000:ℝ))/(r-1)^2),
    abs_of_pos (by positivity : 0 < 2/(r-1))]
  field_simp
  nlinarith only [sq_nonneg (r-2)]

theorem OuterApprox.cap {A B : Vec} (H : OuterApprox k r A B ε δ)
    (hk : 0 < k) (hr : 1 < r) (hz : scale*k*r ≤ 48) (he : ε ≤ 1) : N A ≤ 4901 := by
  obtain ⟨z,hz',hc,_⟩ := H
  have ht : N (actualC k r) ≤ 100*(1+scale*k*r) :=
    N_row (baseModes 1).speed ((baseModes 1).out hk) scale_pos hk hr
  have hl := N_sub (z • actualC k r) (z • actualC k r-A)
  rw [sub_sub_cancel,N_mul,hz',one_mul] at hl
  linarith

namespace Step

variable (H : Step k r h C T e)

include H

private theorem row_cap (ha : N (C 0) ≤ 4901) (he : e ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : N (C x) ≤ 5000 := by
  have hc : ContinuousOn C (Icc 0 x) := H.contC.mono (Icc_subset_Icc_right hx.2.le)
  have hd := residual_forward (v := C) (E := fun y => e*y) hx.1.le hc
    ((continuousOn_const (c := e)).mul continuousOn_id)
  refine (hd ?_).trans ?_
  · intro y hy
    have hr := zero_lt_one.trans (H.at_closed (hy.2.trans hx.2).le)
    obtain ⟨u,hu,hc'⟩ := H.row y ⟨hy.1,hy.2.trans hx.2⟩
    refine ⟨h*rate k (r+h*y),2*h/(r+h*y),0,u,e,?_,?_,?_,hu⟩
    · simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero]
      rw [stepRhs_eq] at hc'
      exact hc'
    · simpa only [mul_one] using (hasDerivAt_id' y).const_mul e
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) H.inward.le) hr.le
  linarith only [ha,he,mul_le_of_le_one_right H.nonneg hx.2.le]

theorem tangent_cap (hk : 0 < k) (ha : N (C 0) ≤ 4901) (he : e ≤ 1)
    (ht : N (T 0) ≤ 1000+5000*travel k r+ε) :
    N (T 1) ≤ 1000+5000*travel k (r+h)+(ε+e) := by
  let E (y : ℝ) := 5000*travel k (r+h*y)+e*y
  have hd (x : ℝ) (hx : x ≤ 1) : HasDerivAt E (5000*travelRate k (r+h*x) h+e) x := by
    refine (((travel_deriv k r h x (H.at_closed hx)).const_mul 5000).fun_add
      ((hasDerivAt_id' x).const_mul e)).congr_deriv ?_
    rw [mul_one]
  have hc : ContinuousOn E (Icc 0 1) := fun x hx =>
    (hd x hx.2).continuousAt.continuousWithinAt
  refine (residual_forward zero_le_one H.contT hc ?_).trans ?_
  · intro x hx
    have hr := H.at_open hx.2
    have hs := travel_majorant hk hr H.inward
    obtain ⟨u,hu,hu'⟩ := H.change x hx
    refine ⟨h*rate k (r+h*x),2*h/(r+h*x),0,(h*coupling k (r+h*x)) • J (C x)+u,
      _,?_,hd x hx.2.le,?_,?_⟩
    · rw [stepRhs_eq,add_assoc] at hu'
      simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero]
      exact hu'
    · exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) H.inward.le)
        (zero_lt_one.trans (radius_gt.trans hr)).le
    refine (N_triangle ..).trans (add_le_add ?_ hu)
    rw [N_smul,N_J,mul_comm (5000:ℝ)]
    exact mul_le_mul hs (H.row_cap ha he hx) (N_nonneg _) ((abs_nonneg _).trans hs)
  simp only [E,mul_one,mul_zero,add_zero]
  linarith only [ht]

end Step

end HawkingRadiation.Response.Endpoint
