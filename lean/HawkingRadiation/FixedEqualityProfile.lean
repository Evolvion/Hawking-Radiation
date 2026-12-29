import HawkingRadiation.StabilityQualitative

/-! # The piecewise extremal profile as a function of radius

The charge is the inverse of the strictly decreasing supporting radius,
continued by constants on both sides.  A near-contact point on each
side suffices for a uniform error estimate, including at the joins.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
namespace Fixed
open Stability

variable [Calibration]
variable {e : Exterior} {ρ s r c : ℝ}

theorem radius_mem (hc : c ∈ Icc (0:ℝ) (1/4)) : radius c ∈ Ioo (4:ℝ) 6 := by
  apply Layer.layer_location frameL_mem (by constructor <;> norm_num)
  simpa only [show Layer.ci 0 = 1/4 by norm_num [Layer.ci],sub_zero] using hc

theorem inverse_exists (r : ℝ) :
    ∃ c ∈ Icc (0:ℝ) (1/4), (0 < c → r ≤ radius c) ∧ (c < 1/4 → radius c ≤ r) := by
  by_cases hl : r ≤ radius (1/4)
  · exact ⟨_,right_mem_Icc.mpr (by norm_num),fun _ => hl,fun h => (lt_irrefl _ h).elim⟩
  by_cases hr : radius 0 ≤ r
  · exact ⟨_,left_mem_Icc.mpr (by norm_num),fun h => (lt_irrefl _ h).elim,fun _ => hr⟩
  have hc : ContinuousOn radius (Icc (0:ℝ) (1/4)) := fun _ hx =>
    (Layer.dradius frameL_mem 0 hx).continuousWithinAt
  obtain ⟨c,hc',h⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/4) hc
    (show r ∈ Icc (radius (1/4)) (radius 0) from ⟨le_of_not_ge hl,le_of_not_ge hr⟩)
  exact ⟨c,hc',fun _ => h.ge,fun _ => h.le⟩

def charge (r : ℝ) : ℝ := (inverse_exists r).choose
def A (r : ℝ) : ℝ := Layer.lapse frameL (charge r)
def L (r : ℝ) : ℝ := Layer.L frameL 0 (charge r)
def W (r : ℝ) : ℝ := charge r * L r ^ 2
def M (r : ℝ) : ℝ := L r - W r / r
def f (r : ℝ) : ℝ := 1 - M r / r
def g (r : ℝ) : ℝ := A r * f r
def P (r : ℝ) : ℝ := -(W r / r ^ 2) / 2

theorem mem (r : ℝ) : charge r ∈ Icc (0:ℝ) (1/4) := (inverse_exists r).choose_spec.1

theorem inside (h : 0 < charge r) : r ≤ radius (charge r) :=
  (inverse_exists r).choose_spec.2.1 h

theorem outside (h : charge r < 1/4) : radius (charge r) ≤ r :=
  (inverse_exists r).choose_spec.2.2 h

theorem core_charge (hr : r ≤ radius (1/4)) : charge r = 1/4 := by
  refine (mem r).2.eq_or_lt.resolve_right fun h => ?_
  have hi := Layer.radius_strictAnti frameL_mem (by norm_num : (0:ℝ) < 2)
    (mem r) (right_mem_Icc.mpr (by norm_num)) h
  exact hi.not_ge ((outside h).trans hr)

theorem tail_charge (hr : radius 0 ≤ r) : charge r = 0 := by
  symm
  refine (mem r).1.eq_or_lt.resolve_right fun h => ?_
  have hi := Layer.radius_strictAnti frameL_mem (by norm_num : (0:ℝ) < 2)
    (left_mem_Icc.mpr (by norm_num)) (mem r) h
  exact hi.not_ge (hr.trans (inside h))

theorem layer_charge (hc : c ∈ Icc (0:ℝ) (1/4)) : charge (radius c) = c := by
  have h := Layer.radius_strictAnti frameL_mem (by norm_num : (0:ℝ) < 2)
  exact le_antisymm (le_of_not_gt fun hu =>
    (h hc (mem _) hu).not_ge (inside (hc.1.trans_lt hu)))
    (le_of_not_gt fun hl => (h (mem _) hc hl).not_ge (outside (hl.trans_le hc.2)))

theorem core (hr : r ≤ radius (1/4)) :
    A r = frameA ∧ M r = 2-1/r ∧ W r = 1 := by
  have hl : Layer.L frameL 0 (1/4) = 2 := by
    simpa only [show Layer.ci 0 = 1/4 by norm_num [Layer.ci],sub_zero] using Layer.L_core frameL 0
  simp only [A,M,W,L,core_charge hr,hl]
  refine ⟨rfl,?_,?_⟩ <;> ring

theorem tail (hr : radius 0 ≤ r) :
    A r = 1 ∧ M r = frameM ∧ W r = 0 := by
  have hl : Layer.L frameL 0 0 = frameM := Layer.outerMass_zero frameL
  simp [A,M,W,L,tail_charge hr,hl,Layer.lapse]

theorem lapse_bounds (r : ℝ) : frameA ≤ A r ∧ A r ≤ 1 := by
  have hh := (G_increase (left_mem_Icc.mpr (by norm_num)) (mem r) (mem r).1).1
  rw [Support.G_zero] at hh
  exact ⟨exp_le_exp.mpr (neg_le_neg (G_cap (mem r))),
    exp_le_one_iff.mpr (by linarith [(mem r).1])⟩

theorem charge_estimate (h : Near e ρ s) (hr : r ∈ Icc (101/100:ℝ) 6) :
    |chargeAt e r-charge r| ≤ 3*s := by
  have ht := h.pos
  have he := charge_mem' e (show 1 ≤ r by linarith [hr.1])
  rw [abs_sub_le_iff]
  constructor
  · by_contra! hbad
    obtain ⟨x,hx,hx',hu⟩ := h.contact_right hr (by linarith [(mem r).1])
    have hg := h.location _ (mem r)
      _ (charge_mem' e (show 1 ≤ x by linarith [hr.1,hx.1])) (by linarith)
    have hv := outside (show charge r < 1/4 by linarith [he.2])
    linarith only [hg,hx.1,(abs_le.mp hu).2,hv,sq_pos_of_pos ht]
  by_contra! hbad
  obtain ⟨x,hx,hx',hu⟩ := h.contact_left hr (by linarith [(mem r).2])
  have hg := h.location _ (charge_mem' e (show 1 ≤ x by linarith [hx.1]))
    _ (mem r) (by linarith)
  have hv := inside (show 0 < charge r by linarith [he.1])
  linarith only [hg,hx.2,(abs_le.mp hu).1,hv,sq_pos_of_pos ht]

theorem fields_estimate (h : Near e ρ s) (hr : r ∈ Icc (101/100:ℝ) 6) :
    |e.A r-A r| ≤ 4*s ∧ |e.M r-M r| ≤ 58*s ∧ |e.Z r-W r| ≤ 45*s := by
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hx := charge_mem' e hr'
  have hs := charge_estimate h hr
  have hp := h.powers
  have ht := h.pos
  have hL : |lengthAt e r-L r| ≤ 13*s := by
    have h₁ := abs_le.mp (h.length_error hr)
    have h₂ := abs_le.mp (length_distance hx (mem r))
    rw [abs_le]
    unfold L
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hs,hp.2.2.1,hp.2.2.2.1,ht]
  have hW : |e.Z r-W r| ≤ 45*s := by
    have hu : e.Z r-W r =
        (chargeAt e r-charge r)*(lengthAt e r)^2 +
        charge r*((lengthAt e r-L r)*(lengthAt e r+L r)) := by
      rw [charge_identity _ hr',W]
      ring
    rw [hu]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_of_nonneg (mem r).1]
    have hl : |L r| ≤ 2 := by
      rw [L,abs_of_pos (Layer.L_pos _ _ (by norm_num : (0:ℝ) < 2))]
      exact length_cap (mem r)
    have hh := (abs_add_le (lengthAt e r) (L r)).trans (add_le_add (h.length_small hr) hl)
    have h₁ := mul_le_mul hs
      (pow_le_pow_left₀ (abs_nonneg _) (h.length_small hr) 2) (sq_nonneg _) (by positivity)
    have h₂ := mul_le_mul (mem r).2 (mul_le_mul hL hh
      (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)
    linarith only [h₁,h₂,ht]
  refine ⟨?_,?_,hW⟩
  · have hh := log_error (e.A_pos hr') (frameA_pos.trans_le (lapse_bounds r).1)
      (e.lapse_le_one hr') (lapse_bounds r).2
    rw [one_mul] at hh
    refine hh.trans ?_
    have h₁ := abs_le.mp (h.lapse_coordinate hr)
    have h₂ := abs_le.mp ((G_distance hx (mem r)).trans hs)
    rw [A,Layer.lapse,log_exp,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hp.2.2.1,hp.2.2.2.1,ht]
  rw [mass_identity,M,sub_sub_sub_comm,← sub_div]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_pos (show 0 < r by linarith)]
  linarith only [hL,div_le_self (abs_nonneg (e.Z r-W r)) hr',hW]

theorem outer_estimate (h : Near e ρ s) (hr : r ∈ Icc (101/100:ℝ) ρ) :
    |e.A r-A r| ≤ 4*s ∧ |e.M r-M r| ≤ 58*s := by
  rcases le_total r 6 with hlo|hhi
  · have hi := fields_estimate h ⟨hr.1,hlo⟩
    exact ⟨hi.1,hi.2.1⟩
  have ht := tail (((radius_mem (left_mem_Icc.mpr (by norm_num))).2.le).trans hhi)
  rw [ht.1,ht.2.1]
  have hu := h.outer_data ⟨hhi,hr.2⟩
  constructor <;> linarith only [hu.1,hu.2,h.pos]

end Fixed

end HawkingRadiation
