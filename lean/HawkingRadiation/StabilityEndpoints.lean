import HawkingRadiation.StabilityDefect

/-! # Uniform square-root control of the two endpoints -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

namespace SmallDefect
variable (h : SmallDefect e a ρ t)
include h

theorem lapse_coordinate (hr : r ∈ Icc a 6) :
    |log (e.A r)+G frameL (chargeAt e r)| ≤ 2000001*t^3 := by
  have hp := h.pos
  have hm : log (e.Mg ρ)-scoreAt e r ≤ t^6 := by
    linarith only [h.middle hr,h.gap]
  have hs : t^3 ≤ 1/10000 := by linarith only [h.powers.2.2]
  have aux (δ : ℝ) (hd : |δ| ≤ 1/10000) :
      δ*(log (e.A r)+G frameL (chargeAt e r)) + 1000000*δ^2*log (e.A r) ≤ t^6 := by
    have hh := e.perturbed_bound frameL_mem hd (h.start.trans_le hr.1)
      (by linarith [hr.2,h.large]) (feasible e r) h.large h.mass
    unfold scoreAt at hm
    unfold Exterior.perturbed at hh
    unfold chargeAt
    linarith only [hh,hm]
  have hu := aux (t^3) (by rwa [abs_of_nonneg (by positivity)])
  have hd := aux (-(t^3)) (by rwa [abs_neg,abs_of_nonneg (by positivity)])
  have h₁ := mul_le_mul_of_nonneg_left (h.log_lower hr.1) (by positivity : 0 ≤ t^6)
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < t^3)
  · linarith only [h₁,hd]
  · linarith only [h₁,hu]

theorem log_inner : |log (e.A a) - log frameA| ≤ 2000002*t^3 := by
  rw [log_lapse,sub_neg_eq_add]
  have hp := h.pos
  rcases h.alternative with hc|hl
  · have hg := G_distance (charge_mem' e h.start.le) (right_mem_Icc.mpr (by norm_num))
    have ha := abs_le.mp (h.lapse_coordinate (left_mem_Icc.mpr (by linarith [h.short])))
    have hh := abs_le.mp (hg.trans hc)
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,ha.1,ha.2]
  exact hl.trans (by linarith only [pow_pos hp 3])

theorem log_outer : |log (e.Mg ρ) - log frameM| ≤ 2000003*t^3 := by
  have hp := h.pos
  have h₁ := abs_le.mp h.log_inner
  rw [log_lapse] at h₁
  have h₂ := abs_le.mp h.contact
  unfold slack at h₂
  have hl : 0 ≤ frameL := by linarith [frameL_mem.1]
  rw [frameM,log_mass,abs_le]
  constructor <;> linarith only [h₂.1,h₂.2,mul_le_mul_of_nonneg_left h₁.1 hl,
    mul_le_mul_of_nonneg_left h₁.2 hl,mul_le_mul_of_nonneg_right frameL_mem.2
    (by positivity : 0 ≤ t^3),pow_pos hp 3]

theorem inner : |e.A a-frameA| ≤ 2000002*t^3 :=
  (log_error (e.A_pos h.start.le) frameA_pos (e.lapse_le_one h.start.le)
    frameA_lt_one.le).trans (by simpa using h.log_inner)

theorem outer : |e.Mg ρ-frameM| ≤ 6000009*t^3 := by
  have hρ : 1 ≤ ρ := by linarith [h.large]
  have hp := zero_lt_one.trans_le ((e.mass_ge_one hρ).trans (e.M_le_Mg hρ))
  have he := log_error hp frameM_pos h.mass (by linarith [frameM_lt_two])
  linarith only [he,h.log_outer]

theorem floor (hr : a ≤ r) : 1/2 ≤ e.A r := by
  apply le_trans _ (e.lapse_mono h.start.le (h.start.le.trans hr) hr)
  have hc : 974/1000 ≤ frameA := (core_bounds frameL_mem).1
  linarith only [(abs_le.mp h.inner).1,h.powers.2.2,hc]

theorem length_coordinate (hr : r ∈ Icc a 6) :
    |lengthAt e r-Layer.L frameL 0 (chargeAt e r)| ≤ 13000000*t^3 := by
  have hi := h.start.le.trans hr.1
  have hr' : r ∈ Icc a ρ := ⟨hr.1,by linarith [hr.2,h.large]⟩
  have hf : |scoreAt e r-log frameM| ≤ 2000004*t^3 := by
    have ho := abs_le.mp h.log_outer
    have hg : scoreAt e r ≤ log (e.Mg ρ) := h.score_bound hr' (feasible e r)
    rw [abs_le]
    constructor <;> linarith only [ho.1,ho.2,h.middle hr,h.gap,h.powers.1,
      pow_pos h.pos 3,hg]
  have hc := charge_mem' e hi
  have hs : |log (lengthAt e r)-log (Layer.L frameL 0 (chargeAt e r))| ≤ 4000010*t^3 := by
    have ha := abs_le.mp (h.lapse_coordinate hr)
    have hl := show 0 ≤ frameL by linarith [frameL_mem.1]
    have hm := mul_le_mul_of_nonneg_left ha.1 hl
    have hp := mul_le_mul_of_nonneg_left ha.2 hl
    unfold scoreAt Exterior.score at hf
    rw [log_length,abs_le]
    unfold lengthAt chargeAt at hm hp ⊢
    constructor <;> linarith only [(abs_le.mp hf).1,(abs_le.mp hf).2,hm,hp,pow_pos h.pos 3,
      mul_le_mul_of_nonneg_right frameL_mem.2 (pow_pos h.pos 3).le]
  have he := log_error (b := 3) (e.L_pos hi (e.Z_nonneg r))
    (Layer.L_pos frameL (chargeAt e r) (by norm_num : (0:ℝ) < 2))
    (by linarith [h.length hr' (feasible e r)]) (by linarith [length_cap hc])
  unfold lengthAt at hs ⊢
  linarith only [he,hs,pow_pos h.pos 3]

end SmallDefect
end HawkingRadiation.Stability
