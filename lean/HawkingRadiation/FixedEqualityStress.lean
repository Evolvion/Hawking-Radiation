import HawkingRadiation.FixedEqualityReference

/-! # A comparison primitive for the stress residual

B' = C A' + 2r A V.  Subtract the saturated reference equation and
integrate the difference of the lapse derivatives by parts. The only
losses involve the uniform metric errors times bounded increments of
monotone fields. This avoids differentiating the limiting metric
across a join.
-/

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {a b θ ρ r : ℝ}

namespace Exterior

theorem energy_interval (e : Exterior) (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn e.E (Icc a b) ∧ ∫ r in Icc a b, e.E r = (e.M b-e.M a)/2 := by
  let u := fun r => e.M r/2
  have hd : ∀ x ∈ uIcc a b, HasDerivAt u (e.E x) x := by
    rw [uIcc_of_le hab]
    intro x hx
    apply ((e.dM (ha.trans_le hx.1)).div_const 2).congr_deriv
    ring
  have hi : IntervalIntegrable e.E volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (HasDerivAt.continuousOn hd)
    · exact fun _ hx => hd _ (Ioo_subset_Icc_self hx)
    rw [min_eq_left hab]
    exact fun _ hx => e.E_nonneg (ha.le.trans hx.1.le)
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hi,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,sub_div]

theorem residual_integrable (e : Exterior) (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn e.V (Icc a b) := by
  have hu : Icc a b ⊆ Ici (1:ℝ) := fun _ hx => ha.le.trans hx.1
  have hc : ContinuousOn (Fixed.C e) (Icc a b) := by
    have hh := e.cf.mono hu
    unfold Fixed.C M
    fun_prop
  have hi : ContinuousOn (fun x => (2*x*e.A x)⁻¹) (Icc a b) := by
    refine ContinuousOn.inv₀ ((continuousOn_const.mul continuousOn_id).mul (e.cA.mono hu)) ?_
    intro x hx
    exact (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans (ha.trans_le hx.1)))
      (e.A_pos (hu hx))).ne'
  have hm : AEStronglyMeasurable e.V (volume.restrict (Icc a b)) := by
    refine (((aestronglyMeasurable_deriv (Fixed.B e) _).sub
      ((hc.aestronglyMeasurable measurableSet_Icc).mul (aestronglyMeasurable_deriv e.A _))).mul
      (hi.aestronglyMeasurable measurableSet_Icc)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.mul_apply,Pi.sub_apply,(Fixed.dB e (ha.trans_le hx.1)).deriv]
    have hx' := zero_lt_one.trans (ha.trans_le hx.1)
    have hA := e.A_pos (hu hx)
    field_simp
    ring
  refine Integrable.mono' (((e.energy_interval ha hab).1).const_mul 4) hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (e.V_nonneg (hu hx))]
  unfold V
  linarith only [(abs_le.mp (e.tangential (hu hx))).1]

end Exterior

namespace Fixed

def primitive (e j : Exterior) (θ ρ r : ℝ) :=
  B e r - B j r - C e r * (e.A r-j.A r) + θ*ρ*(5*j.A r+13*r+5*e.M r)

structure Close (e j : Exterior) (a ρ θ : ℝ) : Prop where
  left : 1 < a
  right : 1 ≤ ρ
  pos : 0 < θ
  sat : ∀ r, j.V r = 0
  floor : ∀ r ∈ Icc a ρ, 1/2 ≤ e.A r
  lapse : ∀ r ∈ Icc a ρ, |e.A r-j.A r| ≤ θ
  mass : ∀ r ∈ Icc a ρ, |e.M r-j.M r| ≤ θ

namespace Close
variable {e j : Exterior} (h : Close e j a ρ θ)
include h

theorem mass_bound (hr : r ∈ Icc a ρ) : e.M r ≤ ρ := by
  have hp := h.left.trans_le hr.1
  have hf := mul_nonneg (zero_lt_one.trans hp).le (e.f_nonneg hp.le)
  unfold Exterior.M
  linarith only [hf,hr.2]

theorem primitive_bound (hr : r ∈ Icc a ρ) :
    |primitive e j θ ρ r - (B e r-B j r)| ≤ 32*θ*ρ^2 := by
  have hp := h.left.trans_le hr.1
  have hr' := zero_lt_one.trans hp
  have hρ := zero_lt_one.trans_le h.right
  have ht := h.pos
  have hm := e.mass_ge_one hp.le
  have hb := h.mass_bound hr
  have hc : |C e r| ≤ 9*ρ^2 := by
    unfold C
    rw [abs_le]
    have hi := mul_le_mul hr.2 hb (by linarith) hρ.le
    have hk := pow_le_pow_left₀ hr'.le hr.2 2
    have hn := mul_nonneg hr'.le (show 0 ≤ e.M r by linarith)
    constructor <;> nlinarith only [hi,hk,hn,sq_nonneg r,sq_nonneg ρ]
  have hi := mul_le_mul hc (h.lapse _ hr) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hi
  have hl := j.lapse_le_one hp.le
  have hu := mul_le_mul_of_nonneg_left (show 5*j.A r+13*r+5*e.M r ≤ 23*ρ by
    linarith only [hl,h.right,hb,hr.2]) (show 0 ≤ θ*ρ by positivity)
  have hn := j.A_pos hp.le
  have hk : 0 ≤ θ*ρ*(5*j.A r+13*r+5*e.M r) := by
    have := zero_lt_one.trans_le hm
    positivity
  unfold primitive
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,hu,hk,
    show 0 ≤ θ*ρ^2 by positivity]

theorem derivative (hr : r ∈ Icc a ρ) :
    ∃ d, HasDerivAt (primitive e j θ ρ) d r ∧ e.V r ≤ d := by
  have hp := h.left.trans_le hr.1
  have hr' := zero_lt_one.trans hp
  have hρ := zero_lt_one.trans_le h.right
  have ht := h.pos
  have hj := (j.dA hp).differentiableAt.hasDerivAt
  have he := (e.dA hp).differentiableAt.hasDerivAt
  refine ⟨_,(((dB e hp).fun_sub (dB j hp)).fun_sub
    ((dC e hp).fun_mul (he.fun_sub hj))).fun_add
      ((((hj.const_mul 5).fun_add ((hasDerivAt_id' r).const_mul 13)).fun_add
        ((e.dM hp).const_mul 5)).const_mul (θ*ρ)),?_⟩
  have hh : -(5*ρ*θ) ≤ C e r-C j r := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (h.mass _ hr)).1 hr'.le,
      mul_le_mul_of_nonneg_right hr.2 ht.le]
  have hc : |5*e.M r+10*r*e.E r-8*r| ≤ 13*ρ+10*ρ*e.E r := by
    rw [abs_le]
    have hm := h.mass_bound hr
    have hn := e.mass_ge_one hp.le
    have hE := e.E_nonneg hp.le
    have hu := mul_le_mul_of_nonneg_right hr.2 hE
    constructor <;> linarith only [hm,hn,hu,hr.2,hr',hρ,mul_nonneg hr'.le hE]
  have hi := mul_le_mul hc (h.lapse _ hr) (abs_nonneg _) ((abs_nonneg _).trans hc)
  rw [← abs_mul] at hi
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul hp.le (h.floor _ hr) (by norm_num) hr'.le) (e.V_nonneg hp.le)
  rw [h.sat]
  linarith only [(abs_le.mp hi).2,mul_le_mul_of_nonneg_right hh (dA_nn j hp),hv]

theorem primitive_mono : MonotoneOn (primitive e j θ ρ) (Icc a ρ) := by
  apply mono
  intro r hr
  obtain ⟨d,hd,hv⟩ := h.derivative hr
  exact ⟨d,hd,(e.V_nonneg (h.left.le.trans hr.1)).trans hv⟩

theorem integral_le {x y : ℝ} (hx : a ≤ x) (hy : y ≤ ρ) (hxy : x ≤ y) :
    ∫ r in Icc x y, e.V r ≤ primitive e j θ ρ y-primitive e j θ ρ x := by
  have hh (r : ℝ) (hr : r ∈ Icc x y) :=
    h.derivative (show r ∈ Icc a ρ from Icc_subset_Icc hx hy hr)
  choose d hd hv using hh
  let u (r : ℝ) := if hr : r ∈ Icc x y then d r hr else 0
  have hu (r : ℝ) (hr : r ∈ Icc x y) : HasDerivAt (primitive e j θ ρ) (u r) r := by
    simp only [u,dite_eq_left hr]
    exact hd r hr
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy]
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hxy
    (fun r hr => (hu r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hu r (Ioo_subset_Icc_self hr)).hasDerivWithinAt)
    (e.residual_integrable (h.left.trans_le hx) hxy) ?_
  intro r hr
  simp only [u,dite_eq_left (Ioo_subset_Icc_self hr)]
  exact hv _ _

end Close
end Fixed

end HawkingRadiation
