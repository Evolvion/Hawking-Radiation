import HawkingRadiation.MomentDeficit

/-! # The positive linear moment retained at finite temperature -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Moment
open Density HawkingRadiation.Inner

variable {e f : Exterior} {t u A M a m B D ρ η : ℝ} {r R : ℝ → ℝ}

def factor (A M m : ℝ) := 2*kernelBound*geometric A M m
def cost (A M m B D η : ℝ) :=
  2*kernelBound*fixed A M m B D η + 48*kernelBound*(tailFactor A m)^2 +
    6*price*tailFactor A m + 2*firstCost A m B

theorem factor_pos (ha : 0 < A) (hM : 0 < M) (hm : 0 < m) :
    0 < factor A M m := by
  have := kernelBound_pos
  have := geometric_pos ha hM hm
  unfold factor
  positivity

theorem cost_pos (ha : 0 < A) (hM : 0 < M) (hm : 0 < m) (hb : 0 < B) (hd : 0 ≤ D)
    (hη : 0 < η) : 0 < cost A M m B D η := by
  have := fixed_pos ha hM hm hb hd hη
  have := kernelBound_pos
  have := firstCost_pos ha hm hb
  have := tailFactor_pos ha hm
  have := positive
  unfold cost
  positivity

theorem retain (h : Core e t u r) (g : Anchor f t u A m B R)
    (hρ : 60 ≤ ρ) (ht : t ≤ 1/100) (hm : A ≤ e.A (1+t)) (ha : A ≤ alpha e)
    (hM : 2 ≤ M) (hy : y e (101/100) ≤ M*t)
    (hd : 0 ≤ D) (hw : Inner.budget u (speed e t r) ≤ D*t) (hη : 0 < η)
    (hr : alpha f/alpha e ≤ 2) :
    price*t*first u (speed e t r) + leading e t ≤
      power u phaseMean (speed e t r) + cost A M m B D η*t^2*scaleLog t +
        factor A M m*η*t*excessPos e ρ := by
  have hp := h.pos
  have hK := kernelBound_pos
  have hL := positive
  have hα := alpha_pos e
  have hβ := alpha_pos f
  have hr' := div_pos hβ hα
  have h₀ : alpha f/alpha e*leading f t = leading e t := by unfold leading; field_simp
  have hh := compare (h.profile le_rfl (by norm_num : (1:ℝ)/100 ≤ 1))
    (g.core.profile le_rfl (by norm_num : (1:ℝ)/100 ≤ 1)) hp g.start h.start.2 ⟨hr'.le,hr⟩
    (ramp_integrable h) (ramp_integrable g.core)
  have he := deficit_bound h g hρ ht hm ha hM hy hd hw hη
  have hi := mul_le_mul hr g.bound_power (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have hv := neg_le_abs (power u phaseMean (speed f t R)-leading f t)
  have hv' := (mul_le_mul_of_nonneg_left hv hr'.le).trans hi
  unfold cost factor
  linarith only [hh,h₀,hv',mul_le_mul_of_nonneg_left g.bound_linear (mul_pos hL hp).le,
    mul_le_mul_of_nonneg_left he hK.le,mul_le_mul_of_nonneg_left g.bound_moment hK.le]

end HawkingRadiation.Moment
