import HawkingRadiation.MassLapse
import HawkingRadiation.SupportSlope

/-! # Exact minimisation of the two first-order costs

The proof controls both the slack in log mass and the square of the
log-lapse displacement. Neither a compact range for the lapse nor
a Taylor remainder needs to be assumed.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support

def core (l : ℝ) : ℝ := exp (-G l (1/4))
def mass (l : ℝ) : ℝ := 2 * exp (-K l (1/4) - l * G l (1/4))
def cost (C μ A : ℝ) : ℝ := C * μ + (12 * π - 2 * C) / A
def slack (l μ A : ℝ) : ℝ := log μ - (log 2 + l * log A - K l (1/4))
def displacement (l A : ℝ) : ℝ := log A + G l (1/4)

theorem core_pos (l : ℝ) : 0 < core l := exp_pos _
theorem mass_pos (l : ℝ) : 0 < mass l := mul_pos (by norm_num) (exp_pos _)

theorem log_mass (l : ℝ) : log (mass l) = log 2 - K l (1/4) - l * G l (1/4) := by
  rw [mass, log_mul (by norm_num) (exp_pos _).ne', log_exp]
  ring

theorem candidate_contact (l : ℝ) : slack l (mass l) (core l) = 0 := by
  rw [slack, log_mass, core, log_exp]
  ring

theorem mass_of_slack (l : ℝ) {μ A : ℝ} (hμ : 0 < μ) :
    μ = mass l * exp (l * displacement l A + slack l μ A) := by
  apply log_injOn_pos (mem_Ioi.mpr hμ) (mem_Ioi.mpr (mul_pos (mass_pos _) (exp_pos _)))
  rw [log_mul (mass_pos _).ne' (exp_pos _).ne', log_exp, log_mass, displacement, slack]
  ring

theorem slope_eq (C l : ℝ) : slopeLHS C l = l * C * mass l * core l := by
  rw [slopeLHS_eq, mass, core]
  rw [show -K l (1/4) - (1+l)*G l (1/4) = (-K l (1/4) - l * G l (1/4)) +
    -G l (1/4) by ring, exp_add]
  ring

variable {l C A μ : ℝ}

theorem cost_at_contact (he : slopeLHS C l = 12 * π - 2 * C) :
    cost C (mass l) (core l) = (1 + l) * C * mass l := by
  rw [cost, ← he, slope_eq, mul_div_cancel_right₀ _ (core_pos l).ne']
  ring

theorem cost_exact (hμ : 0 < μ) (ha : 0 < A) (he : slopeLHS C l = 12 * π - 2 * C) :
    cost C μ A = C * mass l *
      (exp (l * displacement l A + slack l μ A) + l * exp (-displacement l A)) := by
  have hd : exp (-displacement l A) = core l / A := by
    rw [displacement, show -(log A + G l (1/4)) = -G l (1/4) - log A by ring,
      exp_sub, exp_log ha, core]
  rw [cost, ← he, slope_eq, hd]
  conv_lhs => lhs; rhs; rw [mass_of_slack (A := A) l hμ]
  ring

private theorem exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 4 ≤ exp x := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ x/2 + 1) (add_one_le_exp (x/2)) 2
  rw [sq (exp _), ← exp_add, add_halves] at h
  linarith

theorem two_cost_gap {u z : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hz : 0 ≤ z) :
    1 + l + z + l ^ 2 * u ^ 2 / 4 ≤ exp (l*u+z) + l * exp (-u) := by
  have hl₀ : 0 < l := by linarith [hl.1]
  rcases le_total 0 u with hu | hu
  · have h := exp_quadratic (show 0 ≤ l*u + z by positivity)
    have h' := mul_le_mul_of_nonneg_left (add_one_le_exp (-u)) hl₀.le
    linarith only [h, h', sq_nonneg z, mul_nonneg (mul_nonneg hl₀.le hu) hz]
  · have h := mul_le_mul_of_nonneg_left (exp_quadratic (neg_nonneg.mpr hu)) hl₀.le
    have hl' : l ^ 2 ≤ l := by nlinarith [hl.2]
    linarith only [h, add_one_le_exp (l*u+z), mul_le_mul_of_nonneg_right hl' (sq_nonneg u)]

theorem cost_stability (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hC : 0 < C) (he : slopeLHS C l = 12 * π - 2 * C)
    (hμ : 0 < μ) (ha : 0 < A) (hs : 0 ≤ slack l μ A) :
    cost C (mass l) (core l) + C * mass l *
      (slack l μ A + l ^ 2 * displacement l A ^ 2 / 4) ≤ cost C μ A := by
  rw [cost_at_contact he, cost_exact hμ ha he]
  linarith only [mul_le_mul_of_nonneg_left (two_cost_gap (u := displacement l A) hl hs)
    (mul_pos hC (mass_pos l)).le]

theorem cost_min (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hC : 0 < C) (he : slopeLHS C l = 12 * π - 2 * C)
    (hμ : 0 < μ) (ha : 0 < A) (hs : 0 ≤ slack l μ A) :
    cost C (mass l) (core l) ≤ cost C μ A := by
  have hm := mass_pos l
  exact le_trans (le_add_of_nonneg_right (by positivity)) (cost_stability hl hC he hμ ha hs)

theorem cost_eq_iff (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hC : 0 < C) (he : slopeLHS C l = 12 * π - 2 * C)
    (hμ : 0 < μ) (ha : 0 < A) (hs : 0 ≤ slack l μ A) :
    cost C μ A = cost C (mass l) (core l) ↔ μ = mass l ∧ A = core l := by
  constructor
  · intro h
    have hm := mass_pos l
    have hl₀ : 0 < l := by linarith [hl.1]
    have hgap := cost_stability hl hC he hμ ha hs
    rw [h] at hgap
    have h₀ : slack l μ A + l ^ 2 * displacement l A ^ 2 / 4 ≤ 0 := by
      apply le_of_mul_le_mul_left _ (mul_pos hC hm)
      linarith
    have hd : displacement l A = 0 := by
      by_contra hn
      have hp := sq_pos_of_ne_zero hn
      have hp' : 0 < l ^ 2 * displacement l A ^ 2 / 4 := by positivity
      linarith
    rw [hd] at h₀
    have hz : slack l μ A = 0 := by linarith
    constructor
    · simpa only [hd, hz, mul_zero, add_zero, exp_zero, mul_one] using mass_of_slack l hμ (A := A)
    · rw [displacement, add_eq_zero_iff_eq_neg] at hd
      exact (exp_log ha).symm.trans (congrArg exp hd)
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Equality of the contact value and the closed-form minimum in Section VI. -/
theorem cost_closed (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hC : 0 < C)
    (he : slopeLHS C l = 12 * π - 2 * C) :
    cost C (mass l) (core l) =
      (1+l) * (2*C * exp (-K l (1/4)) * ((12*π - 2*C) / l) ^ l) ^ (1 / (1+l)) := by
  have hl₀ : 0 < l := by linarith [hl.1]
  have hm := mass_pos l
  have ha := core_pos l
  have hH : (12*π - 2*C) / l = C * mass l * core l := by
    rw [← he, slope_eq]
    field_simp
  rw [cost_at_contact he, mul_assoc, hH,
    rpow_def_of_pos (by positivity : 0 < C * mass l * core l) l,
    rpow_def_of_pos (by positivity) (1 / (1+l))]
  congr 1
  apply log_injOn_pos (mem_Ioi.mpr (mul_pos hC hm)) (mem_Ioi.mpr (exp_pos _))
  rw [log_exp, log_mul (by positivity) (exp_pos _).ne', log_exp,
    log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by norm_num) hC.ne',
    log_mul (by positivity) ha.ne', log_mul hC.ne' hm.ne', log_mass, core, log_exp]
  field_simp
  ring

theorem core_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    974/1000 ≤ core l ∧ core l < 1 := by
  have hg := G_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)
  exact ⟨by unfold core; linarith [hg.2, add_one_le_exp (-G l (1/4))],
    exp_lt_one_iff.mpr (by linarith [hg.1])⟩

theorem mass_upper (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    mass l < 1933/1000 := by
  have hg := (G_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)).1
  have hk := (K_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)).1
  have hb : 279/8000 ≤ K l (1/4) + l * G l (1/4) := by
    nlinarith [hl.1]
  rw [mass, show -K l (1/4) - l*G l (1/4) = -(K l (1/4) + l*G l (1/4)) by ring,
    exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (K l (1/4) + l*G l (1/4))]

/-- A strict separation from the charged vacuum comparison requires no
floating-point evaluation of the optimising root or the layer integrals. -/
theorem below_charged (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hC : 12 ≤ C) :
    cost C (mass l) (core l) < cost C 2 1 := by
  have ha := core_pos l
  have h₁ : C * (2 - mass l) * core l > (12 * π - 2 * C) * (1 - core l) := by
    have hb := mul_le_mul hC (show 67/1000 ≤ 2 - mass l by linarith [mass_upper hl])
      (by norm_num) (by linarith)
    have h₂ := mul_le_mul hb (core_bounds hl).1 (by norm_num) (by linarith only [hb])
    have hu := mul_le_mul_of_nonneg_right
      (show 12 * π - 2 * C ≤ 14 by linarith [pi_lt_d2]) (sub_nonneg.mpr (core_bounds hl).2.le)
    linarith [(core_bounds hl).1]
  unfold cost
  rw [div_one, ← lt_sub_iff_add_lt', div_lt_iff₀ ha]
  linarith

end HawkingRadiation
