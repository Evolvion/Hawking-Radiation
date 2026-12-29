import HawkingRadiation.PrecisionVacuumPoly
import HawkingRadiation.PrecisionJoins
import HawkingRadiation.HarmonicOuterLimit

/-! # The renormalized outer primitive and its uniform shell error -/
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic
open ReferenceWave HawkingRadiation.Finite

def V (r : ℝ) :=
  r^2+3*muStar*r+(11/3)*muStar^2*log r-2*muStar^2*F.eval (2*muStar/r)

namespace Vacuum

def density (r : ℝ) :=
  2*r+3*muStar+(11/3)*muStar^2/r + 4*muStar^3/r^2*F.diff.eval (2*muStar/r)

variable {r R : ℝ}

theorem derivative (hr : 0 < r) : HasDerivAt V (density r) r := by
  have hh := (hasDerivAt_const r (2*muStar)).fun_div (hasDerivAt_id' r) hr.ne'
  have hf := (F.deriv (2*muStar/r)).scomp r hh
  refine (((((hasDerivAt_id' r).fun_pow 2).fun_add ((hasDerivAt_id' r).const_mul
    (3*muStar))).fun_add ((hasDerivAt_log hr.ne').const_mul (11/3*muStar^2))).fun_sub
      (hf.const_mul (2*muStar^2))).congr_deriv ?_
  simp only [density,smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

theorem error_eq (hr : Stability.radius 0 ≤ r) :
    density r - shellDensity r =
      2*r^2/(muStar*(1-muStar/r))*Q (muStar/r) := by
  have hm := muStar_pos
  have hh := (Fixed.radius_mem left).1.trans_le hr
  have hp : 0 < r := by linarith
  have hpos : 0 < r-muStar := by linarith [muStar_lt_two]
  have hu : 0 < 1-muStar/r := sub_pos.mpr ((div_lt_one hp).mpr (by linarith [muStar_lt_two]))
  rw [density,shellDensity,outer hr,travel,Fixed.reference_speed (by linarith), Fixed.g,Fixed.f,
    (Fixed.tail hr).1,(Fixed.tail hr).2.1,show Stability.frameM = muStar from rfl,one_mul,Q,← mul_div_assoc 2 muStar r]
  field_simp
  ring

theorem error (hr : Stability.radius 0 ≤ r) :
    |shellDensity r - density r| ≤ (32/10^18)/r^2 := by
  have hm := muStar_pos
  have hp := (Fixed.radius_mem left).1.trans_le hr
  have hr' : 0 < r := by linarith
  have hv : muStar/r ≤ 1/2 := (div_le_div_iff₀ hr' (by norm_num)).mpr (by linarith [muStar_lt_two])
  have hu : 0 < 1-muStar/r := by linarith
  have hx := Q_bound (show muStar/r ∈ Icc (0:ℝ) (1/2) from ⟨by positivity,hv⟩)
  rw [abs_sub_comm,error_eq hr,abs_mul,abs_of_pos (by positivity : 0 < 2*r^2/(muStar*(1-muStar/r)))]
  calc
    _ ≤ 2*r^2/(muStar*(1/2))*((muStar/r)^4/10^18) := by gcongr; linarith
    _ = 4*muStar^3/10^18/r^2 := by field_simp; ring
    _ ≤ _ := by gcongr; linarith [pow_le_pow_left₀ hm.le muStar_lt_two.le 3]

theorem shell_estimate (hR : Stability.radius 0 ≤ R) :
    |shell (lead limitSpeed R) (lead limitSpeed (Stability.radius 0)) -
      (V R - V (Stability.radius 0))| ≤ 32/10^18 := by
  let r := Stability.radius 0
  have hr : 2 < r := radius_pos left
  have hp : ∀ x ∈ uIcc r R, 0 < x := by
    rw [uIcc_of_le hR]
    intro x hx
    linarith [hx.1]
  have hc : ContinuousOn density (uIcc r R) := by
    intro x hx
    have hh := hp x hx
    have hf : ContinuousAt F.diff.eval (2*muStar/x) := (F.diff.deriv _).continuousAt
    have he := hf.comp (show ContinuousAt (fun t : ℝ => 2*muStar/t) x by fun_prop (disch := positivity))
    have hg : ContinuousAt (fun t : ℝ => 2*t+3*muStar+11/3*muStar^2/t) x := by
      fun_prop (disch := positivity)
    exact (hg.add ((show ContinuousAt (fun t : ℝ => 4*muStar^3/t^2) x by
      fun_prop (disch := positivity)).mul he)).continuousWithinAt
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => derivative (hp x hx)) (hc.intervalIntegrable (μ := volume))
  have hi := (shellDensity_cont hr.le hR).intervalIntegrable_of_Icc (μ := volume) hR
  let bound (x : ℝ) := (32/10^18)/x^2
  have hb : ContinuousOn bound (uIcc r R) := by
    intro x hx
    have := hp x hx
    unfold bound
    fun_prop (disch := positivity)
  have he : (∫ x in r..R, bound x) = -(32/10^18)/R-(-(32/10^18)/r) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(32/10^18)/x) _ hb.intervalIntegrable
    intro x hx
    refine ((hasDerivAt_const x (-(32/10^18):ℝ)).fun_div (hasDerivAt_id' x) (hp x hx).ne').congr_deriv ?_
    unfold bound
    ring
  rw [shell_lead hr.le hR,← hd,← intervalIntegral.integral_sub hi hc.intervalIntegrable,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hR
    (Filter.Eventually.of_forall fun x hx => ?_) hb.intervalIntegrable).trans (he.trans_le ?_)
  · rw [Real.norm_eq_abs]
    exact error hx.1.le
  · have hh : 0 ≤ (32/10^18:ℝ)/R := by have := hp R right_mem_uIcc; positivity
    have ht : (32/10^18:ℝ)/r ≤ 32/10^18 := div_le_self (by norm_num) (by linarith)
    rw [neg_div,neg_div]
    linarith only [hh,ht]

end Vacuum

theorem vacuum : ∀ᶠ s in atTop,
    |shell (1/s) (lead limitSpeed (Stability.radius 0)) -
      (V (outerRadius s) - V (Stability.radius 0))| ≤ 32/10^18 := by
  filter_upwards [eventually_gt_atTop 0,outerRadius_large.eventually
    (eventually_ge_atTop (Stability.radius 0))] with s hs hr
  have he := outer_coord hs
  rw [coordinate_right ((radius_pos left).le.trans hr)] at he
  rw [← he]
  exact Vacuum.shell_estimate hr

theorem vacuum_limit :
    Tendsto (fun s => V (outerRadius s)-principal (cPlus muStar) (bPlus muStar 0) s)
      atTop (𝓝 (23/12*muStar^2)) := by
  have hh : Tendsto (fun s => F.eval (2*muStar/outerRadius s)) atTop (𝓝 (F.eval 0)) :=
    (F.deriv 0).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := 2*muStar)).div_atTop outerRadius_large)
  rw [Vacuum.F_zero] at hh
  have he := (OuterEnd.radialTerm_limit.add ((OuterEnd.ratio_limit.log one_ne_zero).const_mul
    (11/3*muStar^2))).sub (hh.const_mul (2*muStar^2))
  rw [log_one,mul_zero,add_zero,mul_zero,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0,outerRadius_large.eventually (eventually_gt_atTop 0)]
    with s hs hr
  simp only [OuterEnd.radialTerm,OuterEnd.ratio,log_div hr.ne' hs.ne',V,ReferenceWave.principal,cPlus,bPlus]
  ring

end HawkingRadiation.Precision.Harmonic
