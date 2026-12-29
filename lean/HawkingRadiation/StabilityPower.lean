import HawkingRadiation.StabilityFields
import HawkingRadiation.StabilityStress

/-! # The uniform field error and the integral residual -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

open Fixed

def fieldError (e : Exterior) (r : ℝ) :=
  |e.M r-M r| + |e.A r-A r| + |e.g r-g r| + |e.Q r-(-2*P r)|

theorem error_bound (e : Exterior) (hr : 1 ≤ r) :
    fieldError e r ≤ 2*(|e.M r-M r|+|e.A r-A r|)+|e.W r-W r| := by
  have hp := zero_lt_one.trans_le hr
  have he : e.g r-g r = (e.A r-A r)*e.f r+A r*((M r-e.M r)/r) := by
    unfold Exterior.g g f Exterior.M
    field_simp
    ring
  have hw : e.Q r-(-2*P r) = (e.W r-W r)/r^2 := by
    unfold Exterior.W P
    field_simp
  have hg : |e.g r-g r| ≤ |e.A r-A r|+|e.M r-M r| := by
    rw [he]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hp,abs_sub_comm (M r),
      abs_of_nonneg (e.f_nonneg hr),abs_of_pos (frameA_pos.trans_le (lapse_bounds r).1)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (e.f_lt_one hr).le)
      ((mul_le_of_le_one_left (by positivity) (lapse_bounds r).2).trans
        (div_le_self (abs_nonneg _) hr))
  rw [fieldError,hw,abs_div,abs_of_nonneg (sq_nonneg r)]
  linarith only [hg,div_le_self (abs_nonneg (e.W r-W r)) (one_le_pow₀ hr (n:=2))]

/-- Depends on the calibration and the fixed outer cut only. -/
def stabilityConstant (ρ : ℝ) :=
  200*locationFactor + 4*outerConstant ρ + 20000000

theorem stabilityConstant_pos (hρ : 60 ≤ ρ) : 0 < stabilityConstant ρ := by
  unfold stabilityConstant
  linarith only [locationFactor_lower,outerConstant_pos hρ]

namespace SmallDefect

variable (h : SmallDefect e a ρ t)
include h

theorem fields (hr : r ∈ Icc a ρ) : fieldError e r ≤ stabilityConstant ρ*t^2 := by
  have ht := h.pos
  have hk := mul_le_mul_of_nonneg_right locationFactor_lower (sq_nonneg t)
  have hc := outerConstant_pos h.large
  have hs := mul_pos hc (sq_pos_of_pos ht)
  have ht₃ : t^3 ≤ t^2 := pow_le_pow_of_le_one ht.le h.unit (by decide)
  have ht₆ := h.powers.1.trans ht₃
  have hs₆ := mul_le_mul_of_nonneg_left ht₆ hc.le
  unfold stabilityConstant
  refine (error_bound e (h.start.le.trans hr.1)).trans ?_
  rcases le_total r 6 with hu|hu
  · have hi : r ∈ Icc a 6 := ⟨hr.1,hu⟩
    obtain ⟨hA,hM,hW⟩ := h.fields_estimate hi
    have hh := abs_sub_le (e.W r) (e.Z r) (W r)
    linarith only [hA,hM,hW,hh,h.clipped hi,hk,hs,hs₆,ht₆,sq_nonneg t]
  have hi := tail ((radius_mem (left_mem_Icc.mpr (by norm_num))).2.le.trans hu)
  rw [hi.1,hi.2.1,hi.2.2,sub_zero]
  have hh := h.outside.1 r ⟨hu,hr.2⟩
  have hm := abs_sub_le (e.M r) (e.Mg ρ) frameM
  linarith only [hh,hm,h.outer,hk,hs,hs₆,ht₃,abs_nonneg (e.W r),sq_nonneg t]

theorem endpoints : |e.Mg ρ-frameM| + |e.A a-frameA| ≤ stabilityConstant ρ*t^3 := by
  unfold stabilityConstant
  have hl := mul_le_mul_of_nonneg_right locationFactor_lower (pow_pos h.pos 3).le
  have ho := mul_pos (outerConstant_pos h.large) (pow_pos h.pos 3)
  linarith only [h.inner,h.outer,hl,ho,pow_pos h.pos 3]

theorem stress : (∫ r in Icc a ρ, e.V r/r) ≤ stabilityConstant ρ*t^6 := by
  unfold stabilityConstant
  have hl := mul_le_mul_of_nonneg_right locationFactor_lower (pow_pos h.pos 6).le
  have ho := mul_pos (outerConstant_pos h.large) (pow_pos h.pos 6)
  linarith only [h.residual_log,hl,ho,pow_pos h.pos 6]

end SmallDefect
end HawkingRadiation.Stability
