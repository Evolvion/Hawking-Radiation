import HawkingRadiation.SignProjection

/-! # Converting the lapse-response integrand into a mixed pairing -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer HawkingRadiation.Uniform

variable {g : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)}

def turn (P Q : Solution g k (Ioi t)) (x : ℝ) :=
  P.F x*Q.velocity x - P.B x*Q.field x

private theorem turn_sum (P Q : Solution g k (Ioi t)) (x : ℝ) :
    turn P Q x = -Complex.I * (P.W Q x) - 4*k*(leftWave P x*rightWave Q x) := by
  unfold turn Solution.W Solution.F Solution.B leftWave rightWave
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem turn_quotient (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (hr : t < r) :
    turn P Q r / P.W Q r =
      -Complex.I * (1+2*correction (outerRatio P r) (innerRatio Q r)) := by
  have hw := Complex.normSq_pos.mp (ho.W_pos hi ht hk hr)
  have he : mixed P Q r = Complex.I * P.W Q r/(2*k) := by
    exact (wave_incident P Q hk r).symm
  rw [correction_eq ho hi ht hr,he,turn_sum]
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  field_simp
  ring

/-- Equality in thermal coordinates, before rescaling by the temperature. -/
theorem projection_kernel (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (hr : t < r) : projected (P.W Q r) (k * turn P Q r) = response P Q r := by
  rw [projected,mul_div_assoc (k:ℂ),Complex.re_ofReal_mul,turn_quotient ho hi ht hk hr,
    response,kernel,← value_ratio ho hi ht hk hr,value_eq ht hk,P.D_eq Q ht hk,
    Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.one_im,Complex.im_ofNat,Complex.re_ofNat,
    Complex.add_re,Complex.one_re]
  ring

abbrev exteriorSpeed := thermal (Charged.exterior 1) scale
abbrev outer (k : ℝ) : Solution exteriorSpeed k (Ioi scale) := (baseModes 1).outer k
abbrev inner (k : ℝ) : Solution exteriorSpeed k (Ioi scale) := (baseModes 1).inner k

def W (k : ℝ) := (outer k).W (inner k) (scale*radius)
def coupling (k r : ℝ) := scale*k*tangent r

theorem onExterior (hr : 1 < r) : scale < scale*r :=
  lt_mul_of_one_lt_right scale_pos hr

theorem W_eq (k : ℝ) (hr : 1 < r) : W k = (outer k).W (inner k) (scale*r) :=
  (outer k).W_eq (inner k) scale_pos.le (onExterior radius_gt) (onExterior hr)

theorem W_ne (hk : 0 < k) : W k ≠ 0 :=
  Complex.normSq_pos.mp (((baseModes 1).out hk).W_pos ((baseModes 1).inc hk)
    scale_pos hk (onExterior radius_gt))

theorem integrand_projected (hk : 0 < k) (hr : 1 < r) :
    integrand k r = weight k *
      projected (W k) (coupling k r * turn (outer k) (inner k) (scale*r)) := by
  have hi := projection_kernel ((baseModes 1).out hk) ((baseModes 1).inc hk)
    scale_pos hk (onExterior hr)
  change projected ((outer k).W (inner k) (scale*r))
    (k * turn (outer k) (inner k) (scale*r)) =
    (baseModes 1).atCut (baseModes 1) k (scale*r) at hi
  rw [projected_rmul] at hi
  rw [integrand,← hi,projected_rmul,W_eq k hr,coupling]
  ring

theorem integrand_integrable (hk : 0 < k) : IntegrableOn (integrand k) (Ioi 1) := by
  let G (r : ℝ) := scale * (baseModes 1).atCut (baseModes 1) k (scale*r) * weight k
  have hc : ContinuousOn G (Ioi 1) := by
    intro r hr
    have hj := (baseModes 1).atCut_joint (baseModes 1) hk (onExterior hr)
    have hu : ContinuousAt (fun x : ℝ => (k,scale*x)) r := by fun_prop
    exact ((continuousAt_const.mul (hj.comp (x := r)
      (f := fun x : ℝ => (k,scale*x)) hu)).mul continuousAt_const).continuousWithinAt
  have hm : Measurable tangent :=
    (Direction.lapse.optical_measurable 1).comp (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (((decay_integrable zero_lt_one).const_mul 11000).const_mul
    (budget scale k * weight k)) ?_ ?_
  · apply (hm.aestronglyMeasurable.mul (hc.aestronglyMeasurable measurableSet_Ioi)).congr
    exact .of_forall fun _ => (mul_assoc ..).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using integrand_bound hk hx

end HawkingRadiation.Response.Endpoint
