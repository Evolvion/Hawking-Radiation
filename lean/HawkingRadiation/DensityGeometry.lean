import HawkingRadiation.Density
import HawkingRadiation.ThroatIntegral

/-!
# A continuous weighted multiplier for the core estimate

We damp the positive part of J − cL by D⁻¹ √(L/t). Its derivative
pays for a continuous radial primitive, avoiding decomposition into
the possibly infinitely many components of the positive set.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e : Exterior} {t r c : ℝ}

def L (e : Exterior) (r : ℝ) := √(e.τ^2 + 4*e.Dcore r)
def y (e : Exterior) (r : ℝ) := log ((L e r + e.τ)/(L e r - e.τ))/(4*π)

theorem D_pos (e : Exterior) (hr : 1 < r) : 0 < e.Dcore r := by
  have ha := e.A_pos hr.le
  have hf := e.f_pos hr
  have hr0 : 0 < r := by linarith
  unfold Exterior.Dcore Exterior.potential Exterior.g
  positivity

theorem L_sq (e : Exterior) (hr : 1 < r) : L e r^2 = e.τ^2+4*e.Dcore r := by
  have := D_pos e hr
  exact sq_sqrt (by positivity)

theorem tau_lt_L (e : Exterior) (hr : 1 < r) : e.τ < L e r :=
  lt_of_pow_lt_pow_left₀ 2 (sqrt_nonneg _) (by rw [L_sq e hr]; linarith [D_pos e hr])

theorem L_pos (e : Exterior) (hr : 1 < r) : 0 < L e r :=
  e.temperature.1.trans (tau_lt_L e hr)

theorem dL (e : Exterior) (hr : 1 < r) :
    HasDerivAt (L e) (2*e.A r*e.Jcore r/L e r) r := by
  have hp := D_pos e hr
  have hL := L_pos e hr
  apply ((((e.dDcore hr).const_mul 4).const_add (e.τ^2)).sqrt (by positivity)).congr_deriv
  change _ / (2 * L e r) = _
  field_simp
  ring

theorem J_upper (e : Exterior) (hr : 1 < r) : e.Jcore r ≤ r^6 * L e r := by
  have hx : 0 < r := by linarith
  have hL := L_pos e hr
  have hp := e.potential_nonneg hr.le
  have h := e.j_bound hr.le
  calc e.Jcore r
    _ ≤ r * (r^3 * √(e.τ^2+4*r^6*e.potential r)) :=
      mul_le_mul_of_nonneg_left (by linarith [e.g_nonneg hr.le]) hx.le
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, sq_sqrt (by positivity), mul_pow, L_sq e hr, Exterior.Dcore]
      linarith only [mul_nonneg (mul_nonneg (show 0 ≤ r^8 by positivity)
        (sub_nonneg.mpr (one_le_pow₀ (n := 4) hr.le))) (sq_nonneg e.τ)]

theorem y_pos (e : Exterior) (hr : 1 < r) : 0 < y e r := by
  have h := sub_pos.mpr (tau_lt_L e hr)
  exact div_pos (log_pos ((one_lt_div h).mpr (by linarith [e.temperature.1]))) (by positivity)

theorem dy (hr : 1 < r) (ht : e.τ = 4*π*t) :
    HasDerivAt (y e) (-t*e.A r*e.Jcore r/(e.Dcore r*L e r)) r := by
  have hL := L_pos e hr
  have hD := D_pos e hr
  have hp := e.temperature.1
  have hm := sub_pos.mpr (tau_lt_L e hr)
  have hprod : (L e r + e.τ)*(L e r - e.τ) = 4 * e.Dcore r := by
    nlinarith only [L_sq e hr]
  have h := dL e hr
  apply (((((h.add_const e.τ).fun_div (h.sub_const e.τ) hm.ne').log
    (by positivity))).div_const (4*π)).congr_deriv
  field_simp
  linear_combination (norm := ring) -4*e.A r*e.Jcore r*e.Dcore r*ht +
    4*π*t*e.A r*e.Jcore r*hprod

theorem D_eq (hr : 1 < r) (ht : e.τ = 4*π*t) :
    e.Dcore r = t^2 * Throat.W (y e r) := by
  have hp := e.temperature.1
  have hL := L_pos e hr
  have hm := sub_pos.mpr (tau_lt_L e hr)
  have h : (L e r+e.τ)/(L e r-e.τ) - 1 = 2*e.τ/(L e r-e.τ) := by
    field_simp
    ring
  unfold Throat.W y
  rw [mul_div_cancel₀ _ (by positivity : 4*π ≠ 0), exp_log (by positivity), h, ← mul_div_assoc, ← mul_assoc,
    ← mul_pow, mul_comm t, ← ht]
  field_simp
  linarith only [L_sq e hr]

theorem yL_lower (hr : 1 < r) (ht : e.τ = 4*π*t) : t ≤ y e r * L e r := by
  have hp := e.temperature.1
  have hL := L_pos e hr
  have hm := sub_pos.mpr (tau_lt_L e hr)
  have h := log_le_sub_one_of_pos (show 0 < (L e r - e.τ)/(L e r + e.τ) by positivity)
  rw [← inv_div,log_inv, inv_div] at h
  have b : e.τ/L e r ≤ 1 - (L e r-e.τ)/(L e r+e.τ) := by
    field_simp
    nlinarith only [mul_nonneg hp.le hm.le]
  have z : e.τ/L e r ≤ log ((L e r+e.τ)/(L e r-e.τ)) := by linarith only [b,h]
  rw [div_le_iff₀ hL] at z
  unfold y
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),mul_comm t,← ht]
  exact z

/-- The extra square root makes the logarithmic accumulation summable. -/
def root (e : Exterior) (t r : ℝ) := √(L e r / t)
def raw (e : Exterior) (t c r : ℝ) :=
  root e t r * ((e.Jcore r - c * L e r) / e.Dcore r)
def damp (e : Exterior) (t c r : ℝ) := max (raw e t c r) 0
def rate (e : Exterior) (t c r : ℝ) :=
  e.A r * L e r * damp e t c r / (2*e.Dcore r)

theorem root_pos (e : Exterior) (ht : 0 < t) (hr : 1 < r) : 0 < root e t r :=
  sqrt_pos_of_pos (div_pos (L_pos e hr) ht)

theorem root_sq (e : Exterior) (ht : 0 < t) (hr : 1 < r) :
    root e t r ^ 2 = L e r/t := sq_sqrt (div_pos (L_pos e hr) ht).le

theorem raw_nonpos (e : Exterior) (hr : 1 < r) (hc : r^6 ≤ c) :
    raw e t c r ≤ 0 := by
  have hw := (J_upper e hr).trans (mul_le_mul_of_nonneg_right hc (L_pos e hr).le)
  exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (D_pos e hr).le)

theorem rate_nonneg (e : Exterior) (t c : ℝ) (hr : 1 < r) : 0 ≤ rate e t c r := by
  have ha := e.A_pos hr.le
  have hl := L_pos e hr
  have hd := D_pos e hr
  unfold rate damp
  positivity

theorem droot (e : Exterior) (ht : 0 < t) (hr : 1 < r) :
    HasDerivAt (root e t) (root e t r * e.A r * e.Jcore r / L e r ^ 2) r := by
  have hL := L_pos e hr
  have hz := root_pos e ht hr
  apply (((dL e hr).div_const t).sqrt (by positivity)).congr_deriv
  change _ / (2*root e t r) = _
  field_simp
  rw [root_sq e ht hr]
  field_simp

theorem draw (e : Exterior) (c : ℝ) (ht : 0 < t) (hr : 1 < r) :
    ∃ z, HasDerivAt (raw e t c) z r ∧
      (1 ≤ c → 0 ≤ raw e t c r →
        z + rate e t c r ≤ root e t r * (4 * e.g r * e.U r) / e.Dcore r) := by
  have hd := D_pos e hr
  have hl := L_pos e hr
  have hz := root_pos e ht hr
  have ha := e.A_pos hr.le
  let j := 2*e.A r+4*e.g r*e.U r-2*e.A r*e.V r - c*(2*e.A r*e.Jcore r/L e r)
  refine ⟨root e t r*j/e.Dcore r + raw e t c r *
    (e.A r*e.Jcore r/L e r^2 - e.A r*e.Jcore r/e.Dcore r), ?_, ?_⟩
  · apply ((droot e ht hr).fun_mul (((e.dJcore hr).fun_sub ((dL e hr).const_mul c)).fun_div
      (e.dDcore hr) hd.ne')).congr_deriv
    unfold raw j
    field_simp
    ring
  intro hc hw
  have hij := nonneg_of_mul_nonneg_right hw hz
  rw [le_div_iff₀ hd,zero_mul] at hij
  have hj : c*L e r ≤ e.Jcore r := sub_nonneg.mp hij
  have hj' : L e r ≤ e.Jcore r := (le_mul_of_one_le_left hl.le hc).trans hj
  have hp := hl.trans_le hj'
  have hj₁ : j ≤ 4 * e.g r * e.U r := by
    have hh : 2*e.A r ≤ c*(2*e.A r*e.Jcore r/L e r) := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hc)
      rw [le_div_iff₀ hl]
      exact mul_le_mul_of_nonneg_left hj' (by positivity)
    unfold j
    linarith only [hh,mul_nonneg ha.le (e.V_nonneg hr.le)]
  have hh : e.A r*e.Jcore r/L e r^2 - e.A r*e.Jcore r/e.Dcore r ≤
      -(e.A r * L e r / (2*e.Dcore r)) := by
    have hh₁ : e.A r*e.Jcore r/L e r^2 ≤ e.A r*e.Jcore r/(2*e.Dcore r) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [L_sq e hr, hd, sq_nonneg e.τ]
    have hh₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj' ha.le)
      (show 0 ≤ 2*e.Dcore r by positivity)
    field_simp at hh₁ hh₂ ⊢
    linarith only [mul_le_mul_of_nonneg_right hh₁ hp.le, mul_le_mul_of_nonneg_right hh₂ (sq_nonneg (L e r))]
  rw [rate,damp,max_eq_left hw]
  have hx := mul_le_mul_of_nonneg_left hh hw
  rw [mul_neg, ← mul_div_assoc, mul_comm (raw e t c r) (e.A r*L e r)] at hx
  linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj₁ hz.le) hd.le, hx]

def price (η : ℝ) := 4*π+5+4/η

theorem price_pos {η : ℝ} (hη : 0 < η) : 0 < price η := by unfold price; positivity

theorem root_upper (ht : 0 < t) (hτ : e.τ = 4*π*t) (hr : 1 < r) (hb : r ≤ 101/100)
    {η : ℝ} (hη : 0 < η) :
    root e t r ≤ price η + η / t * √(e.f r) := by
  have ha := e.A_pos hr.le
  have hp := e.temperature.1
  have hf := e.f_pos hr
  have hx : 0 < r := by linarith
  have hu : L e r ≤ e.τ+4*√(e.f r) := by
    have hh : r*e.A r ≤ 2 := (mul_le_of_le_one_right hx.le (e.lapse_le_one hr.le)).trans
      (by linarith)
    have hD : e.Dcore r ≤ 4*e.f r := by
      unfold Exterior.Dcore Exterior.potential Exterior.g
      nlinarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hh 2) hf.le]
    apply le_of_sq_le_sq _ (by positivity)
    rw [L_sq e hr,add_sq,mul_pow, sq_sqrt hf.le]
    linarith only [hD,mul_nonneg hp.le (sqrt_nonneg (e.f r))]
  have hh : root e t r ^2 ≤ 4*π+4*(√(e.f r)/t) := by
    rw [root_sq e ht hr, div_le_iff₀ ht]
    rw [hτ] at hu
    field_simp
    linarith only [hu]
  by_cases h : root e t r ≤ price η
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hz : 4/η < root e t r := by unfold price at h; linarith [pi_pos]
  have hw : 4*π ≤ root e t r * price η := by
    have : 1 ≤ root e t r := by unfold price at h; linarith [pi_pos,show 0 < 4/η by positivity]
    exact (show 4*π ≤ price η by unfold price; linarith [show 0 < 4/η by positivity]).trans
      (le_mul_of_one_le_left (price_pos hη).le this)
  apply le_of_mul_le_mul_left _ (root_pos e ht hr)
  have hc := mul_le_mul_of_nonneg_right (div_lt_iff₀ hη |>.mp hz).le
    (show 0 ≤ √(e.f r)/t by positivity)
  rw [div_mul_eq_mul_div η, mul_div_assoc η]
  linarith only [hh,hw,hc]

theorem price_bound (ht : 0 < t) (hτ : e.τ = 4*π*t) (hr : 1 < r) (hb : r ≤ 101/100)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (ha' : a ≤ e.A r) :
    root e t r * (4 * e.g r * e.U r) / e.Dcore r ≤
      4/a^2 * (price η * (e.A r * e.U r / r) + η/t * (√(e.f r)*e.U r)) := by
  have hf := e.f_pos hr
  have hA := e.A_pos hr.le
  have hU := e.U_nonneg hr
  have hx : 0 < r := by linarith
  have hd := D_pos e hr
  have hh : e.A r*e.U r/r ≤ e.U r := by
    rw [div_le_iff₀ hx]
    exact (mul_le_of_le_one_left hU (e.lapse_le_one hr.le)).trans
      (le_mul_of_one_le_right hU hr.le)
  calc root e t r * (4 * e.g r * e.U r) / e.Dcore r
    _ = 4/(r*(e.A r)^2) * (root e t r*(e.A r*e.U r/r)) := by
      unfold Exterior.Dcore Exterior.potential Exterior.g
      field_simp
    _ ≤ _ := by
      have hz := root_pos e ht hr
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          ((pow_le_pow_left₀ ha.le ha' 2).trans (le_mul_of_one_le_left (sq_nonneg _) hr.le))
      · have hv := mul_le_mul_of_nonneg_right (root_upper ht hτ hr hb hη)
          (show 0 ≤ e.A r*e.U r/r by positivity)
        rw [add_mul] at hv
        exact hv.trans (add_le_add le_rfl (by rw [mul_assoc]; gcongr))

theorem rate_cont (e : Exterior) (c : ℝ) (ht : 0 < t) (hr : 1 < r) :
    ContinuousAt (rate e t c) r := by
  obtain ⟨_,hw,_⟩ := draw e c ht hr
  exact (((e.dA hr).continuousAt.mul (dL e hr).continuousAt).mul
    (hw.continuousAt.sup continuousAt_const)).div
    (continuousAt_const.mul (e.dDcore hr).continuousAt) (by have := D_pos e hr; positivity)

/-- Radial primitive from the moving cutoff. -/
def fund (e : Exterior) (t c a r : ℝ) := ∫ u in a..r, rate e t c u

theorem dfund (e : Exterior) (c : ℝ) (ht : 0 < t) (hr : 1 < r) {a : ℝ} (ha : 1 < a) :
    HasDerivAt (fund e t c a) (rate e t c r) r := by
  have hh := rate_cont e c ht hr
  have h : ContinuousOn (rate e t c) (Ioi 1) := fun _ h => (rate_cont e c ht h).continuousWithinAt
  have hs : uIcc a r ⊆ Ioi (1:ℝ) := fun _ hx => lt_of_lt_of_le (lt_min ha hr) hx.1
  exact intervalIntegral.integral_hasDerivAt_right ((h.mono hs).intervalIntegrable)
    (h.stronglyMeasurableAtFilter isOpen_Ioi r hr) hh

theorem fund_nonneg (e : Exterior) (t : ℝ) {a : ℝ} (ha : 1 < a) (hc : a^6 ≤ c)
    (hr : 1 < r) : 0 ≤ fund e t c a r := by
  unfold fund
  rcases le_total a r with h|h
  · exact intervalIntegral.integral_nonneg h (fun u hu => rate_nonneg _ _ _ (ha.trans_le hu.1))
  have hz : (∫ u in a..r, rate e t c u) = ∫ _u in a..r, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge h]
    intro u hu
    have hu' := hr.trans_le hu.1
    have hw := raw_nonpos (t := t) e hu' ((pow_le_pow_left₀
      (zero_lt_one.trans hu').le hu.2 6).trans hc)
    simp [rate,damp,max_eq_right hw]
  simp [hz]

end HawkingRadiation.Density
