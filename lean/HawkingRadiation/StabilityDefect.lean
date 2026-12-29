import HawkingRadiation.FixedEqualityProfile

/-! # Finite stability at a moving inner cut -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

/-- The two observation radii and the mass restriction of the stability lemma. -/
structure Cuts (e : Exterior) (a ρ : ℝ) : Prop where
  start : 1 < a
  short : a ≤ 101/100
  pressure : 0 < e.Q a
  large : 60 ≤ ρ
  mass : e.Mg ρ ≤ 3

/-- The defect in the finite stability lemma. Its two possible inner tests
are the cap charge and the supporting lapse. -/
def defect (e : Exterior) (a ρ : ℝ) :=
  log (e.Mg ρ) - scoreAt e a + (slack frameL (e.Mg ρ) (e.A a))^2 +
    min ((chargeAt e a-1/4)^2) ((displacement frameL (e.A a))^2)

theorem Cuts.lower (h : Cuts e a ρ) :
    0 ≤ log (e.Mg ρ) - scoreAt e a :=
  sub_nonneg.mpr (e.finite_support_sharp frameL_mem h.start
    (by linarith [h.short,h.large]) (feasible e _) h.large h.mass)

theorem Cuts.nonneg (h : Cuts e a ρ) : 0 ≤ defect e a ρ :=
  add_nonneg (add_nonneg h.lower (sq_nonneg _)) (le_min (sq_nonneg _) (sq_nonneg _))

/-- The sixth root parameter keeps the square-root and cube-root rates
polynomial. The upper bound can be strict even if the defect vanishes. -/
structure SmallDefect (e : Exterior) (a ρ t : ℝ) : Prop extends Cuts e a ρ where
  pos : 0 < t
  small : t ≤ 1/1000000000
  fit : defect e a ρ ≤ t^6

namespace SmallDefect

variable (h : SmallDefect e a ρ t)
include h

theorem unit : t ≤ 1 := by linarith [h.small]

theorem powers : t^6 ≤ t^3 ∧ 1000000000*t^3 ≤ t^2 ∧ t^3 ≤ 1/1000000000 := by
  have ht := h.pos
  exact ⟨pow_le_pow_of_le_one ht.le h.unit (by decide),
    by linarith only [mul_le_mul_of_nonneg_right h.small (sq_nonneg t)],
    (pow_le_of_le_one ht.le h.unit (by decide : (3:ℕ) ≠ 0)).trans h.small⟩

theorem gap : log (e.Mg ρ) - scoreAt e a ≤ t^6 :=
  le_trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (le_min (sq_nonneg _) (sq_nonneg _)))) h.fit

theorem contact : |slack frameL (e.Mg ρ) (e.A a)| ≤ t^3 := by
  have ht := h.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,← pow_mul]
  exact le_trans ((le_add_of_nonneg_left h.toCuts.lower).trans
    (le_add_of_nonneg_right (le_min (sq_nonneg _) (sq_nonneg _)))) h.fit

theorem alternative : |chargeAt e a-1/4| ≤ t^3 ∨ |displacement frameL (e.A a)| ≤ t^3 := by
  have ht := h.pos
  have hh : min ((chargeAt e a-1/4)^2) ((displacement frameL (e.A a))^2) ≤ t^6 :=
    le_trans (le_add_of_nonneg_left (add_nonneg h.toCuts.lower (sq_nonneg _))) h.fit
  rcases min_le_iff.mp hh with hu | hu
  · left
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← pow_mul]
    exact hu
  right
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,← pow_mul]
  exact hu

theorem score_bound (hr : r ∈ Icc a ρ) (hw : w ∈ Icc 0 (e.Z r)) :
    e.score frameL r w ≤ log (e.Mg ρ) :=
  e.finite_support_sharp frameL_mem (h.start.trans_le hr.1) hr.2 hw h.large h.mass

theorem middle (hr : r ∈ Icc a 6) : scoreAt e a ≤ scoreAt e r :=
  e.score_compare frameL_mem h.start hr.1 (feasible e _) fun _ hw =>
    (e.score_increasing frameL_mem (h.start.trans_le hr.1) hr.2).monotoneOn hw
      (feasible e _) hw.2

theorem length (hr : r ∈ Icc a ρ) (hw : w ∈ Icc 0 (e.Z r)) : e.L r w ≤ 201/100 := by
  have hs := h.score_bound hr hw
  have hl := (abs_le.mp h.contact).2
  have hr' := h.start.le.trans hr.1
  have hp := e.L_pos hr' hw.1
  have ha := log_le_log (e.A_pos h.start.le) (e.lapse_mono h.start.le hr' hr.1)
  unfold Exterior.score at hs
  unfold slack at hl
  have hb : log (e.L r w)-log 2 ≤ t^3 := by
    linarith only [hs,hl,K_cap (e.c_mem hr' hw),mul_le_mul_of_nonneg_left ha
      (show 0 ≤ frameL by linarith [frameL_mem.1])]
  have he := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 2) hp)
  rw [log_div (by norm_num) hp.ne'] at he
  have ht : (999/1000:ℝ) ≤ 2/e.L r w := by linarith only [he,hb,h.powers.2.2]
  linarith only [(le_div_iff₀ hp).mp ht]

theorem log_lower (hr : a ≤ r) : -2 ≤ log (e.A r) := by
  have hr' := h.start.le.trans hr
  have ha := log_le_log (e.A_pos h.start.le) (e.lapse_mono h.start.le hr' hr)
  have hl := (abs_le.mp h.contact).2
  unfold slack at hl
  have hρ : 1 ≤ ρ := by linarith [h.large]
  have hm := log_nonneg ((e.mass_ge_one hρ).trans (e.M_le_Mg hρ))
  have hk := (K_bounds frameL_mem (show (0:ℝ) ≤ 1/4 by norm_num)).1
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  by_contra! hbad
  have hx := mul_lt_mul_of_pos_left (ha.trans_lt hbad)
    (show 0 < frameL by linarith [frameL_mem.1])
  linarith only [hx,hl,hm,hk,hu,h.powers.2.2,frameL_mem.1]

end SmallDefect
end HawkingRadiation.Stability
