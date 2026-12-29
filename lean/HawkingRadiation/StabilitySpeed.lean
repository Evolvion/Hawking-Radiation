import HawkingRadiation.StabilityContact

/-! # A uniform speed estimate at all radii between the two cuts -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

variable [Calibration]
variable {e f : Exterior} {ρ s r : ℝ}

omit [Calibration] in
theorem charge_identity (e : Exterior) (hr : 1 ≤ r) :
    e.Z r = chargeAt e r*(lengthAt e r)^2 := by
  unfold chargeAt lengthAt Exterior.c
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 (e.L_pos hr (e.Z_nonneg _)).ne')).symm

omit [Calibration] in
theorem mass_identity (e : Exterior) (r : ℝ) :
    e.M r = lengthAt e r - e.Z r/r := by simp [lengthAt,Exterior.L]

omit [Calibration] in
theorem speed_bound (e f : Exterior) (hr : 1 < r) :
    |e.g r-f.g r| ≤ |e.A r-f.A r| + |e.M r-f.M r| := by
  have hh : e.g r-f.g r =
      (e.A r-f.A r)*e.f r - (e.M r-f.M r)/r*f.A r := by
    have hu : 0 < r := by linarith
    unfold Exterior.g Exterior.M
    field_simp
    ring
  rw [hh]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (e.f_nonneg hr.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) (e.f_lt_one hr.le).le
  rw [abs_mul,abs_of_pos (f.A_pos hr.le)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (f.lapse_le_one hr.le)).trans
    (by rw [abs_div,abs_of_pos (show 0 < r by linarith)]; exact div_le_self (abs_nonneg _) hr.le)

namespace Near
variable (h : Near e ρ s) (g : Near f ρ s)
include h

theorem length_small (hr : r ∈ Icc (101/100:ℝ) 6) : |lengthAt e r| ≤ 3 := by
  rw [abs_of_pos (show 0 < lengthAt e r from e.L_pos (by linarith [hr.1]) (e.Z_nonneg _))]
  linarith [h.short' hr]

theorem mass_at_six : frameM - 14*s ≤ e.M 6 := by
  have h₆ : (6:ℝ) ∈ Icc (101/100:ℝ) 6 := by constructor <;> norm_num
  have hr : (1:ℝ) ≤ 6 := by norm_num
  have hc := charge_mem' e hr
  have hl := length_distance hc (left_mem_Icc.mpr (by norm_num))
  rw [sub_zero,abs_of_nonneg hc.1,show Layer.L frameL 0 0 = frameM from
    Layer.outerMass_zero frameL] at hl
  have he := (abs_le.mp (h.length_error h₆)).1
  have hz : e.Z 6 ≤ s*3^2 := by
    rw [charge_identity _ hr,← sq_abs]
    exact mul_le_mul h.right_charge (pow_le_pow_left₀ (abs_nonneg _) (h.length_small h₆) 2)
      (sq_nonneg _) h.pos.le
  rw [mass_identity]
  linarith only [hz,(abs_le.mp hl).1,he,h.right_charge,h.powers.2.2.1,h.powers.2.2.2.1,h.pos]

theorem outer_data (hr : r ∈ Icc (6:ℝ) ρ) :
    |e.M r-frameM| ≤ 14*s ∧ |e.A r-1| ≤ s := by
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hρ := hr'.trans hr.2
  have hp := h.powers
  have ht : s^4 ≤ s := by linarith [hp.2.1,hp.2.2.1,hp.2.2.2.1,h.pos]
  constructor
  · have hm := log_error (zero_lt_one.trans_le ((e.mass_ge_one hρ).trans (e.M_le_Mg hρ)))
      frameM_pos h.mass (by linarith [frameM_lt_two])
    have hh := (e.M_le_Mg hr').trans (e.optical_mass_mono hr' hρ hr.2)
    rw [abs_le]
    constructor
    · have h₆ := h.mass_at_six.trans (e.mass_mono (by norm_num : (6:ℝ) ∈ Ici (1:ℝ)) hr' hr.1)
      linarith
    linarith only [hh,ht,h.outer,hm,le_abs_self (e.Mg ρ - frameM),h.pos]
  · have hl := log_error (e.A_pos (show (1:ℝ) ≤ 6 by norm_num)) zero_lt_one
      (e.lapse_le_one (by norm_num)) le_rfl
    rw [log_one,sub_zero,abs_of_nonpos (log_nonpos (e.A_pos (by norm_num)).le
      (e.lapse_le_one (by norm_num)))] at hl
    have ha := e.lapse_mono (by norm_num : (6:ℝ) ∈ Ici (1:ℝ)) hr' hr.1
    rw [abs_of_nonpos (sub_nonpos.mpr (e.lapse_le_one hr'))]
    linarith only [ha,h.far_lapse,ht,(abs_le.mp hl).1]

include g

theorem cap_distance (hr : r ∈ Icc (101/100:ℝ) 6) : |e.Z r-f.Z r| ≤ 77*s := by
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hc := charge_mem' f hr'
  have hu : e.Z r-f.Z r =
      (chargeAt e r-chargeAt f r)*(lengthAt e r)^2 +
      chargeAt f r*((lengthAt e r-lengthAt f r)*(lengthAt e r+lengthAt f r)) := by
    rw [charge_identity _ hr',charge_identity _ hr']
    ring
  rw [hu]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_of_nonneg hc.1]
  have hp := h.pos
  have hh := (abs_add_le (lengthAt e r) (lengthAt f r)).trans
    (add_le_add (h.length_small hr) (g.length_small hr))
  have h₁ := mul_le_mul (h.charge_distance g hr)
    (pow_le_pow_left₀ (abs_nonneg _) (h.length_small hr) 2) (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul hc.2 (mul_le_mul (h.coordinates g hr).2 hh
    (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
  linarith only [h₁,h₂,hp]

theorem speed (hr : r ∈ Icc (101/100:ℝ) ρ) :
    |e.g r-f.g r| ≤ 104*s ∧ |e.A r-f.A r| ≤ 6*s ∧ |e.M r-f.M r| ≤ 98*s := by
  have hr' : 1 < r := by linarith [hr.1]
  have ht := speed_bound e f hr'
  have hp := h.pos
  suffices hh : |e.A r-f.A r| ≤ 6*s ∧ |e.M r-f.M r| ≤ 98*s from
    ⟨by linarith only [ht,hh.1,hh.2],hh⟩
  rcases le_total r 6 with hlo|hhi
  · have hi : r ∈ Icc (101/100:ℝ) 6 := ⟨hr.1,hlo⟩
    have hx := h.coordinates g hi
    refine ⟨hx.1,?_⟩
    rw [mass_identity,mass_identity,sub_sub_sub_comm,← sub_div]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_of_pos (show 0 < r by linarith)]
    linarith only [hx.2,div_le_self (abs_nonneg (e.Z r-f.Z r)) hr'.le,h.cap_distance g hi]
  have hi : r ∈ Icc (6:ℝ) ρ := ⟨hhi,hr.2⟩
  have ha := h.outer_data hi
  have hb := g.outer_data hi
  have hc := abs_sub_le (e.M r) frameM (f.M r)
  have hd := abs_sub_le (e.A r) 1 (f.A r)
  rw [abs_sub_comm frameM] at hc
  rw [abs_sub_comm 1] at hd
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc,hd,hp]

end Near
end HawkingRadiation.Stability
