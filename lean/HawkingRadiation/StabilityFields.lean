import HawkingRadiation.StabilityLocation

/-! # Uniform bounds on the clipped fields -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

namespace SmallDefect
variable (h : SmallDefect e a ρ t)
include h

open Fixed

theorem fields_estimate (hr : r ∈ Icc a 6) :
    |e.A r-A r| ≤ 4*(locationFactor*t^2) ∧ |e.M r-M r| ≤ 58*(locationFactor*t^2) ∧ |e.Z r-W r| ≤ 45*(locationFactor*t^2) := by
  have hr' : 1 ≤ r := h.start.le.trans hr.1
  have hx := charge_mem' e hr'
  have hs := h.charge_estimate hr
  have hp := h.powers.2.1
  have hk := mul_le_mul_of_nonneg_right locationFactor_lower (sq_nonneg t)
  have hK : 0 < locationFactor := by linarith [locationFactor_lower]
  have hl₀ : |lengthAt e r| ≤ 3 := by
    rw [abs_of_pos (show 0 < lengthAt e r from e.L_pos hr' (e.Z_nonneg r))]
    have he : lengthAt e r ≤ 201/100 := h.length ⟨hr.1,by linarith [h.large,hr.2]⟩ (feasible e _)
    linarith
  have ht := h.pos
  have hL : |lengthAt e r-L r| ≤ 13*(locationFactor*t^2) := by
    have h₁ := abs_le.mp (h.length_coordinate hr)
    have h₂ := abs_le.mp (length_distance hx (mem r))
    rw [abs_le]
    unfold L
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs,hp,hk,pow_pos ht 3]
  have hW : |e.Z r-W r| ≤ 45*(locationFactor*t^2) := by
    have hu : e.Z r-W r =
        (chargeAt e r-Fixed.charge r)*(lengthAt e r)^2 +
        Fixed.charge r*((lengthAt e r-L r)*(lengthAt e r+L r)) := by
      rw [charge_identity _ hr',W]
      ring
    rw [hu]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_of_nonneg (mem r).1]
    have hl : |L r| ≤ 2 := by
      rw [L,abs_of_pos (Layer.L_pos _ _ (by norm_num : (0:ℝ) < 2))]
      exact length_cap (mem r)
    have hh := (abs_add_le (lengthAt e r) (L r)).trans (add_le_add hl₀ hl)
    have h₁ := mul_le_mul hs
      (pow_le_pow_left₀ (abs_nonneg _) hl₀ 2) (sq_nonneg _) (by positivity)
    have h₂ := mul_le_mul (mem r).2 (mul_le_mul hL hh
      (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
    linarith only [h₁,h₂,mul_pos hK (sq_pos_of_pos ht)]
  refine ⟨?_,?_,hW⟩
  · have hh := log_error (e.A_pos hr') (frameA_pos.trans_le (lapse_bounds r).1)
      (e.lapse_le_one hr') (lapse_bounds r).2
    rw [one_mul] at hh
    refine hh.trans ?_
    have h₁ := abs_le.mp (h.lapse_coordinate hr)
    have h₂ := abs_le.mp ((G_distance hx (mem r)).trans hs)
    rw [A,Layer.lapse,log_exp,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hp,hk,pow_pos ht 3]
  rw [mass_identity,M,sub_sub_sub_comm,← sub_div]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos (show 0 < r by linarith)]
  linarith only [hL,div_le_self (abs_nonneg (e.Z r-W r)) hr',hW]


end SmallDefect
end HawkingRadiation.Stability
