import HawkingRadiation.SignSlowWall
import HawkingRadiation.SignOptical

/-! # Control of the reflected product near and far from the lapse change -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer Real HawkingRadiation.Uniform

variable {k r : ℝ}

def reflection (k r : ℝ) :=
  ‖correction (outerRatio (outer k) (scale*r)) (innerRatio (inner k) (scale*r))‖

theorem reflection_nonneg (k r : ℝ) : 0 ≤ reflection k r := norm_nonneg _

theorem reflection_small (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : 1 < r)
    (hz : k*(scale*r) ≤ 1) :
    reflection k r ≤ 2000/3 := by
  let x := scale*r
  have hx := onExterior hr
  have ht := scale_pos
  have ho : Outgoing (outer k) := (baseModes 1).out hk
  have hi : Incoming (inner k) := (baseModes 1).inc hk
  have he : mixed (outer k) (inner k) x = Complex.I * W k / (2*k) := by
    rw [W_eq k hr]
    exact (wave_incident _ _ hk x).symm
  have hd := reflected_small (baseModes 1).speed ho hk hx hz
  have hs : ‖leftWave (outer k) x * rightWave (inner k) x‖ ≤ 50/k := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (inner_size hi ht hx).2.2 (norm_nonneg _)).trans hd
  rw [reflection,correction_eq ho hi ht hx,norm_div,he,norm_div,norm_mul Complex.I,Complex.norm_I,
    one_mul,norm_mul (2:ℂ),Complex.norm_of_nonneg hk.le,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hw' := low_W_lower hk hw
  have hp := norm_pos_iff.mpr (W_ne hk)
  rw [div_le_iff₀ (by positivity)]
  refine hs.trans ?_
  field_simp
  linarith

theorem reflection_far (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : 1 < r) :
    reflection k r * √(k*(scale*r)) ≤ 5050 := by
  rcases le_total (k*(scale*r)) 1 with hz|hz
  · exact (mul_le_of_le_one_right (reflection_nonneg ..)
      (Real.sqrt_le_one.mpr hz)).trans ((reflection_small hk hw hr hz).trans (by norm_num))
  exact correction_large (baseModes 1).speed ((baseModes 1).out hk)
    ((baseModes 1).inc hk) scale_pos hk (onExterior hr) hz

theorem tangent_far (hr : 2 ≤ r) : |tangent r| ≤ (4/10000)/r := by
  have hy : 1 < r := by linarith
  have hp := zero_lt_one.trans hy
  have hh := sub_pos.mpr hy
  rw [tangent,schwarzschild_tangent hy radius_gt,ite_eq_right (by unfold radius; linarith)]
  unfold radius
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [hr,sq_nonneg (r-2)]
  field_simp
  nlinarith only [hr,sq_nonneg (r-2)]

theorem reflected_envelope (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : 1 < r) :
    |tangent r| * (reflection k r * √(k*(scale*r))) / √r ≤ 10*envelope r := by
  have hx := zero_lt_one.trans hr
  have ht := scale_pos
  have hp := sqrt_pos.mpr hx
  rcases le_total r 2 with hh|hh
  · have hz : k*(scale*r) ≤ 2/10000 := by
      linarith only [mul_le_mul_of_nonneg_left hh (mul_pos ht hk).le,hw]
    have hs : √(k*(scale*r)) ≤ 3/200 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have hc : reflection k r * √(k*(scale*r)) ≤ 10 :=
      (mul_le_mul (reflection_small hk hw hr (by linarith)) hs
        (sqrt_nonneg _) (by norm_num)).trans (by norm_num)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (abs_nonneg _)) hp.le).trans ?_
    rw [mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (tangent_envelope hr) (by norm_num)
  refine (div_le_div_of_nonneg_right (mul_le_mul (tangent_far hh) (reflection_far hk hw hr)
    (mul_nonneg (reflection_nonneg ..) (sqrt_nonneg _)) (by positivity)) hp.le).trans ?_
  unfold envelope
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (spike_pos hr).le)
    (by norm_num : (0:ℝ) ≤ 10))
  rw [decay]
  field_simp
  norm_num

end HawkingRadiation.Response.Endpoint
