import HawkingRadiation.StabilityGap

/-! # Comparison of two near-optimal layers

Locate a point of near contact to the right of a high charge, and to
the left of a low one. The orientation of the layer rules out two
widely separated charges at the same radius. Neither geometry has
to be the limiting piecewise-smooth layer.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability
open Support

variable [Calibration]
variable {e f : Exterior} {ρ s a b r c d : ℝ}

theorem G_distance (hc : c ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |G frameL c-G frameL d| ≤ |c-d| := by
  rcases le_total c d with h|h
  · have hh := G_increase hc hd h
    rw [abs_sub_comm,abs_of_nonneg (by linarith [hh.1] : 0 ≤ G frameL d-G frameL c),
      abs_sub_comm c,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2
  have hh := G_increase hd hc h
  rw [abs_of_nonneg (by linarith [hh.1] : 0 ≤ G frameL c-G frameL d),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh.2

theorem K_distance (hc : c ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |K frameL c-K frameL d| ≤ |c-d| := by
  rcases le_total c d with h|h
  · have hh := K_increase hc hd h
    rw [abs_sub_comm,abs_of_nonneg hh.1,abs_sub_comm c,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2
  have hh := K_increase hd hc h
  rw [abs_of_nonneg hh.1,abs_of_nonneg (sub_nonneg.mpr h)]
  exact hh.2

theorem length_distance (hc : c ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Icc (0:ℝ) (1/4)) :
    |Layer.L frameL 0 c-Layer.L frameL 0 d| ≤ 4*|c-d| := by
  have hp := show (0:ℝ) < 2 by norm_num
  have hh := log_error (Layer.L_pos frameL c hp) (Layer.L_pos frameL d hp) (length_cap hc) (length_cap hd)
  rw [log_length,log_length] at hh
  refine hh.trans ?_
  have hg := abs_le.mp (G_distance hc hd)
  have hk := abs_le.mp (K_distance hc hd)
  have hl := show 0 ≤ frameL by linarith [frameL_mem.1]
  rw [show 4*|c-d| = 2*(2*|c-d|) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [hk.1,hk.2,mul_le_mul_of_nonneg_left hg.1 hl,
    mul_le_mul_of_nonneg_left hg.2 hl,mul_le_mul_of_nonneg_right
      (show frameL ≤ 1 by linarith [frameL_mem.2]) (abs_nonneg (c-d))]

namespace Near
variable (h : Near e ρ s) (g : Near f ρ s)
include h

theorem contact_right (hr : r ∈ Icc (101/100:ℝ) 6) (hc : 2*s ≤ chargeAt e r) :
    ∃ x ∈ Icc r 6, chargeAt e r-2*s ≤ chargeAt e x ∧
      |x-radius (chargeAt e x)| ≤ 20*s^2 := by
  obtain ⟨b,hb,hb'⟩ := intermediate_value_Icc' hr.2
    ((charge_continuous e).mono (Icc_subset_Icc hr.1 le_rfl))
    (show chargeAt e r-s ∈ Icc (chargeAt e 6) (chargeAt e r) by
      constructor <;> linarith [h.right_charge,h.pos])
  obtain ⟨x,hx,hx'⟩ := h.must_approach hr.1 hb.2 hb.1 (by linarith)
  have hu := (h.charge_control (hr.1.trans hx.1) hb.2 hx.2.le).2
  exact ⟨x,⟨hx.1,hx.2.le.trans hb.2⟩,by linarith,hx'⟩

theorem contact_left (hr : r ∈ Icc (101/100:ℝ) 6) (hc : chargeAt e r ≤ 1/4-2*s) :
    ∃ x ∈ Icc (101/100:ℝ) r, chargeAt e x ≤ chargeAt e r+2*s ∧
      |x-radius (chargeAt e x)| ≤ 20*s^2 := by
  obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc' hr.1
    ((charge_continuous e).mono (Icc_subset_Icc le_rfl hr.2))
    (show chargeAt e r+s ∈ Icc (chargeAt e r) (chargeAt e (101/100)) by
      constructor <;> linarith [h.left_charge,h.pos])
  obtain ⟨x,hx,hx'⟩ := h.must_approach ha.1 hr.2 ha.2 (by linarith)
  have hu := (h.charge_control ha.1 (hx.2.le.trans hr.2) hx.1).2
  exact ⟨x,⟨ha.1.trans hx.1,hx.2.le⟩,by linarith,hx'⟩

include g

theorem charge_le (hr : r ∈ Icc (101/100:ℝ) 6) : chargeAt e r-chargeAt f r ≤ 5*s := by
  by_contra! hbad
  have ht := h.pos
  have hr' : 1 ≤ r := by linarith [hr.1]
  have ha := charge_mem' e hr'
  have hb := charge_mem' f hr'
  obtain ⟨x,hx,hx',hu⟩ := h.contact_right hr (by linarith [hb.1])
  obtain ⟨y,hy,hy',hv⟩ := g.contact_left hr (by linarith [ha.2])
  have hg := h.location _ (charge_mem' f (show 1 ≤ y by linarith [hy.1]))
    _ (charge_mem' e (show 1 ≤ x by linarith [hx.1])) (by linarith)
  linarith only [hg,hx.1,hy.2,(abs_le.mp hu).2,(abs_le.mp hv).1,sq_pos_of_pos ht]

theorem charge_distance (hr : r ∈ Icc (101/100:ℝ) 6) :
    |chargeAt e r-chargeAt f r| ≤ 5*s :=
  abs_sub_le_iff.mpr ⟨h.charge_le g hr,g.charge_le h hr⟩

theorem coordinates (hr : r ∈ Icc (101/100:ℝ) 6) :
    |e.A r-f.A r| ≤ 6*s ∧ |lengthAt e r-lengthAt f r| ≤ 21*s := by
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hx := charge_mem' e hr'
  have hy := charge_mem' f hr'
  have hs := h.charge_distance g hr
  have hp := h.powers
  constructor
  · have hh := log_error (e.A_pos hr') (f.A_pos hr') (e.lapse_le_one hr') (f.lapse_le_one hr')
    rw [one_mul] at hh
    refine hh.trans ?_
    have h₁ := abs_le.mp (h.lapse_coordinate hr)
    have h₂ := abs_le.mp (g.lapse_coordinate hr)
    have h₃ := abs_le.mp ((G_distance hx hy).trans hs)
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hp.2.2.1,hp.2.2.2.1,h.pos]
  · have h₁ := abs_le.mp (h.length_error hr)
    have h₂ := abs_le.mp (g.length_error hr)
    have h₃ := abs_le.mp (length_distance hx hy)
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hs,hp.2.2.1,hp.2.2.2.1,h.pos]

end Near
end HawkingRadiation.Stability
