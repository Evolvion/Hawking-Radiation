import HawkingRadiation.SignKernel
import HawkingRadiation.SignColdWall

/-! # Absolute low-frequency control of the incoming Schwarzschild field -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer WaveCert

variable {k r a b : ℝ}

theorem schwarzschild_speed (r : ℝ) :
    exteriorSpeed (scale*r) = 1-1/r := by
  rw [exteriorSpeed,scale,base_thermal ⟨zero_lt_one,le_rfl⟩,Layer.RN,sub_self,zero_div,
    sub_zero,mul_one]

/-- At fixed z = 1/2 the Schwarzschild field cannot be small. The first
short leg avoids a logarithm in the elementary transport estimate. -/
theorem low_field_wall (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : scale*k*r = 1/2) :
    33/100 ≤ ‖(inner k).field (scale*r)‖ := by
  have ht := scale_pos
  have hi : Incoming (inner k) := (baseModes 1).inc hk
  have ha : 16 ≤ r := by
    apply le_of_mul_le_mul_left _ (mul_pos ht hk)
    linarith
  have leg (a b : ℝ) (ha : 1 < a) (hb : a ≤ b) :
      ‖(inner k).field (scale*a) - (inner k).field (scale*b)‖ ≤
        scale*k/(1-1/a)*(b-a) := by
    have ha' := zero_lt_one.trans ha
    refine ColdSpeed.drift hk ht hi ha hb (sub_pos.mpr ((div_lt_one ha').mpr ha)) ?_
    intro s hs
    rw [schwarzschild_speed]
    exact sub_le_sub_left (one_div_le_one_div_of_le ha' hs.1) _
  have h₃ := (norm_sub_norm_le ..).trans (leg (21/20) 16 (by norm_num) (by norm_num))
  have h₄ := (norm_sub_norm_le ..).trans (leg 16 r (by norm_num) ha)
  norm_num at h₃ h₄
  linarith only [mul_pos ht hk,hr,hw,h₃,h₄,ColdSpeed.low_field_start ht hi]

end HawkingRadiation.Response.Endpoint
