import HawkingRadiation.TransitionEndpoint

/-! # The endpoint sign as an integral over thermal frequency -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer HawkingRadiation.Uniform
variable {k r : ℝ}

def radius : ℝ := 10001/10000
def scale : ℝ := baseScale 1
def tangent (r : ℝ) := Direction.lapse.optical 1 r radius
def integrand (k r : ℝ) :=
  tangent r * (scale * (baseModes 1).atCut (baseModes 1) k (scale*r)) * weight k

def spectral (k : ℝ) := ∫ r in Ioi 1, integrand k r

theorem radius_gt : 1 < radius := by norm_num [radius]
theorem scale_pos : 0 < scale := baseScale_pos _
theorem scale_le_one : scale ≤ 1 := baseScale_le_one ⟨zero_lt_one,le_rfl⟩
theorem scale_lower : 1/13 < scale := by
  rw [scale,baseScale_eq ⟨zero_lt_one,le_rfl⟩]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [pi_lt_d2])

theorem tangent_bound (hr : 1 < r) : |tangent r| ≤ 11000/r := by
  have hp := zero_lt_one.trans hr
  have hy := sub_pos.mpr hr
  rw [tangent,schwarzschild_tangent hr radius_gt]
  unfold radius
  split
  next h =>
    rw [abs_one,le_div_iff₀ hp]
    linarith
  next h =>
    have hh := le_of_not_gt h
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10001/10000-1)]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num :
      (0:ℝ) ≤ 10001/10000-1)).trans ?_
    rw [abs_of_pos (by positivity : 0 < (1+4*((10001:ℝ)/10000-1))/(r-1)^2),
      abs_of_pos (by positivity : 0 < 2/(r-1))]
    field_simp
    nlinarith only [hh,sq_nonneg (r-10001/10000)]

theorem decay_integral : (∫ r in Ioi 1, decay r) = 2 := by
  have he : (∫ r in Ioi 1, decay r) = ∫ r : ℝ in Ioi 1, r^(-3/2:ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hp := zero_lt_one.trans (show (1:ℝ) < x from hx)
    rw [decay,sqrt_eq_rpow,show (-3/2:ℝ) = -(1+1/2) by norm_num,
      rpow_neg hp.le,rpow_add hp,rpow_one,one_div]
  rw [he,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem integrand_bound (hk : 0 < k) (hr : 1 < r) :
    ‖integrand k r‖ ≤ budget scale k * weight k * (11000 * decay r) := by
  have ht := scale_pos
  have hw := weight_pos hk
  have hu := zero_lt_one.trans hr
  have hv := budget_pos ht hk
  have hh : scale ≤ √scale :=
    le_sqrt_of_sq_le (by nlinarith [scale_le_one])
  have ha := (baseModes 1).atCut_bound (baseModes 1) hk (lt_mul_of_one_lt_right ht hr)
  change |(baseModes 1).atCut (baseModes 1) k (scale*r)| ≤ budget scale k / √(scale*r) at ha
  rw [sqrt_mul ht.le] at ha
  rw [integrand,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hw]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (tangent_bound hr)
    (mul_le_mul hh ha (abs_nonneg _) (sqrt_nonneg _)) (by positivity) (by positivity)) hw.le).trans_eq ?_
  unfold decay
  have hs := sqrt_pos.mpr ht
  field_simp

theorem spectral_bound (hk : 0 < k) :
    ‖spectral k‖ ≤ 22000 * (budget scale k * weight k) := by
  refine (norm_integral_le_of_norm_le
    (((decay_integrable zero_lt_one).const_mul 11000).const_mul (budget scale k * weight k))
      ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using integrand_bound hk hr
  rw [integral_const_mul,integral_const_mul,decay_integral]
  ring

theorem joint : Integrable (Function.uncurry integrand)
    ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 1))) := by
  let G (z : ℝ × ℝ) :=
    scale * (baseModes 1).atCut (baseModes 1) z.1 (scale*z.2) * weight z.1
  have hc : ContinuousOn G ((Ioi (0:ℝ)) ×ˢ (Ioi 1)) := by
    rintro ⟨k,r⟩ ⟨hk,hr⟩
    have hw : ContinuousAt weight k := by
      unfold weight Spectrum.p
      fun_prop (disch := exact (Spectrum.exp_sub_one_pos hk).ne')
    have hj := (baseModes 1).atCut_joint (baseModes 1) hk (lt_mul_of_one_lt_right scale_pos hr)
    have hu : ContinuousAt (fun z : ℝ × ℝ => (z.1,scale*z.2)) (k,r) := by fun_prop
    exact ((continuousAt_const.mul (hj.comp (x := (k,r)) (f := fun z : ℝ × ℝ => (z.1,scale*z.2)) hu)).mul (hw.comp continuousAt_fst)).continuousWithinAt
  have hm : Measurable (fun z : ℝ × ℝ => tangent z.2) :=
    (Direction.lapse.optical_measurable 1).comp (measurable_const.prodMk measurable_snd)
  refine Integrable.mono' ((weighted_integrable scale_pos).integrable.mul_prod
    ((decay_integrable zero_lt_one).const_mul 11000)) ?_ ?_ <;> rw [Measure.prod_restrict]
  · have hg := hc.aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioi.prod measurableSet_Ioi)
    apply (hm.aestronglyMeasurable.mul hg).congr
    exact .of_forall fun ⟨_,_⟩ => (mul_assoc ..).symm
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz using
    integrand_bound hz.1 hz.2

theorem spectral_integrable : IntegrableOn spectral (Ioi 0) := joint.integral_prod_left

/-- The order of integration agrees with the frequency-by-frequency verifier. -/
theorem spectral_eq : (∫ k in Ioi 0, spectral k) = lapsePrice 1 radius := by
  refine (integral_integral_swap (f := integrand) joint).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  unfold integrand
  simp_rw [mul_assoc,integral_const_mul]
  rfl

end HawkingRadiation.Response.Endpoint
