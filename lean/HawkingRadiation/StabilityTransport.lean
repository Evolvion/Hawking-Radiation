import HawkingRadiation.StabilityOuterScore
import HawkingRadiation.StabilityEndpoints

/-! # Charge transport from the two-sided support -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

namespace SmallDefect
variable (h : SmallDefect e a ρ t)
include h

theorem left : a ≤ 6 := by linarith [h.short]

theorem gap_six : log (e.Mg ρ) - e.score frameL 6 (e.Z 6) ≤ t^6 :=
  (sub_le_sub_left (h.middle (right_mem_Icc.mpr h.left)) _).trans h.gap

theorem outer_lengths : ∀ r ∈ Icc (6:ℝ) ρ, ∀ w ∈ Icc 0 (e.Z r), e.L r w ≤ 201/100 :=
  fun _ hr _ hw => h.length ⟨h.left.trans hr.1,hr.2⟩ hw

theorem left_charge : 1/4 - t^2 ≤ chargeAt e a := by
  have hc := charge_mem' e h.start.le
  have hg := G_increase hc (right_mem_Icc.mpr (by norm_num)) hc.2
  have ha := (abs_le.mp (h.lapse_coordinate (left_mem_Icc.mpr h.left))).1
  have ht := (abs_le.mp h.log_inner).2
  rw [log_lapse] at ht
  linarith only [hg.1,ha,ht,h.powers.2.1,pow_pos h.pos 3]

theorem right_charge : chargeAt e 6 ≤ t^2 := by
  have hc := charge_mem' e (by norm_num : (1:ℝ) ≤ 6)
  have hg := (G_bounds frameL_mem hc.1).1
  have ha := (abs_le.mp (h.lapse_coordinate (right_mem_Icc.mpr h.left))).2
  have hu := Outer.lapse_loss frameL_mem h.large h.mass h.gap_six h.outer_lengths
  have hv := log_distance (show (1:ℝ)/2 ≤ 1 by norm_num) (h.floor h.left)
  rw [log_one,abs_of_nonneg (sub_nonneg.mpr (e.lapse_le_one (by norm_num : (1:ℝ) ≤ 6)))] at hv
  linarith only [hg,ha,hu,le_abs_self (0-log (e.A 6)),hv,h.powers.1,h.powers.2.1,
    pow_pos h.pos 3]

theorem charge_control (ha : a ≤ x) (hb : y ≤ 6) (hab : x ≤ y) :
    (chargeAt e x-chargeAt e y)/20 ≤ log (e.A y)-log (e.A x)+t^2 ∧
    chargeAt e y ≤ chargeAt e x+t^2 := by
  have ha' : 1 ≤ x := h.start.le.trans ha
  have hb' := ha'.trans hab
  have ha₁ := abs_le.mp (h.lapse_coordinate ⟨ha,hab.trans hb⟩)
  have hb₁ := abs_le.mp (h.lapse_coordinate ⟨ha.trans hab,hb⟩)
  have hu := log_le_log (e.A_pos ha') (e.lapse_mono ha' hb' hab)
  rcases le_total (chargeAt e x) (chargeAt e y) with hc|hc
  · have hg := G_increase (charge_mem' e ha') (charge_mem' e hb') hc
    constructor <;> linarith only [hg.1,ha₁.2,hb₁.1,ha₁.1,hb₁.2,hu,hc,
      h.powers.2.1,pow_pos h.pos 3]
  have hg := G_increase (charge_mem' e hb') (charge_mem' e ha') hc
  constructor <;> linarith only [hg.1,ha₁.2,hb₁.1,hc,h.powers.2.1,pow_pos h.pos 3]

theorem continuous_charge : ContinuousOn (chargeAt e) (Icc a 6) := by
  intro r hr
  have hr' : 1 ≤ r := h.start.le.trans hr.1
  have hi : Icc a 6 ⊆ Ici (1:ℝ) := fun x hx => show 1 ≤ x from h.start.le.trans hx.1
  have hz := e.continuous_Z.mono hi
  have hm := continuousOn_id.mul (continuousOn_const (c := (1:ℝ)) |>.sub (e.cf.mono hi))
  have hl := (hm r hr).add ((hz r hr).div continuousWithinAt_id (by linarith : r ≠ 0))
  exact (hz r hr).div (hl.pow 2) (pow_ne_zero 2 (e.L_pos hr' (e.Z_nonneg _)).ne')

theorem near_radius (hr : r ∈ Icc a 6)
    (hh : (e.x r (e.Z r)-X frameL (chargeAt e r))^2/25 < t^4) :
    |r-radius (chargeAt e r)| ≤ 20*t^2 := by
  have hr₀ := h.start.trans_le hr.1
  have ht := h.pos
  have hL : 0 < lengthAt e r := e.L_pos hr₀.le (e.Z_nonneg _)
  have hL' : lengthAt e r ≤ 201/100 :=
    h.length ⟨hr.1,by linarith [hr.2,h.large]⟩ (feasible e _)
  let c := chargeAt e r
  have hX : |X frameL c| ≤ 3 := by
    have hh := X_mem frameL_mem (charge_mem' e hr₀.le)
    unfold c
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2]
  have hg : |e.x r (e.Z r) - X frameL c| ≤ 5*t^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    unfold c
    linarith only [hh]
  have hi : r-radius c = (e.x r (e.Z r)-X frameL c)*lengthAt e r +
      X frameL c*(lengthAt e r-Layer.L frameL 0 c) := by
    have he : e.x r (e.Z r)*lengthAt e r = r := div_mul_cancel₀ _ hL.ne'
    unfold radius Layer.radius
    linarith only [he]
  change |r-radius c| ≤ _
  rw [hi]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hL]
  have h₁ := mul_le_mul hg hL' hL.le (by positivity)
  have h₂ := mul_le_mul hX (h.length_coordinate hr) (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂,h.powers.2.1,pow_pos h.pos 3]

end SmallDefect
end HawkingRadiation.Stability
