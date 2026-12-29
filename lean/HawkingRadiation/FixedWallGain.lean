import HawkingRadiation.FixedWallCompare
import HawkingRadiation.InnerWall

/-! # The finite speed of convergence of the visible mass

Keep the positive Planck gain for the thermal slab [1,2]. The same
inequality which bounds the core lapse also bounds the mass between
the fixed wall and the first thermal radius. This gives the logarithmic
accuracy needed in the outgoing impedance.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Density Support Transfer

variable {ρ : ℝ} {e : ℕ → Exterior} {t : ℕ → ℝ}

theorem finite_gain :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Exterior) (t ρ : ℝ), 0 < t → 60 ≤ ρ → e.Mg ρ ≤ 3 →
      t*ρ ≤ 1/2 → C*t*(e.Mg (1/t)-e.Mg ρ) ≤ gain e t ρ := by
  obtain ⟨C,hC,hh⟩ := Heat.Slab.planck_gain (B := 1) zero_lt_one
  refine ⟨C/2,by positivity,?_⟩
  intro e t ρ ht hρ hm ha
  have hr : 1 < ρ := by linarith
  have hs := model_data ht hρ hm
  have hg := actual_data e ht hr
  have hi := (model_mass ht hρ hm).gap
  have he : t*e.Mg ρ = Far.mass e t (t*ρ) := by
    rw [Far.mass_eq _ ht,mul_div_cancel_left₀ _ ht.ne']
  have hu := visible_slab e ht hg.start zero_lt_one ha he hi
  have hw := hh hu hs.represents hg.represents hs.finite hg.finite
  rw [← luminosity_integral,← luminosity_integral,Far.mass_eq _ ht] at hw
  unfold gain power
  linarith only [hw]

theorem gain_rate (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hm : ∀ᶠ n in atTop, (e n).Mg ρ ≤ 3) (h : Competitor sphericalPower e)
    (hw : early e t ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, gain (e n) (t n) ρ ≤ K*(t n)^2*scaleLog (t n) := by
  obtain ⟨B,hB,hb⟩ := shift_gain hρ c hm
  obtain ⟨C,hC,hc⟩ := hw
  refine ⟨B+C+1,by positivity,?_⟩
  filter_upwards [hb,hc,c.support hρ (-1) (by norm_num),c.log_one] with n hn hh hu hl
  have ht := scale_pos c.scale n
  have hx : 0 ≤ penalty*(excessPos (e n) ρ+(alpha (e n)-AStar)^2/8) := by
    have hz : 0 ≤ excessPos (e n) ρ := le_max_right _ _
    exact mul_nonneg penalty_pos.le (by positivity)
  rw [lt_div_iff₀ ht] at hu
  have hd : -t n < atCut (e n) ρ-atCut (reference (e n).τ) ρ := by linarith only [hu,hx]
  have ha := mul_lt_mul_of_pos_left hd ht
  unfold shift at hn
  unfold leading lossChange loss at hh
  unfold atCut cost at ha
  simp only [mul_sub,mul_add,← mul_div_assoc] at hh ha
  linarith only [ha,hh,hn,h.cheaper n,mul_le_mul_of_nonneg_left hl (sq_nonneg (t n))]

theorem slow_mass (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hm : ∀ᶠ n in atTop, (e n).Mg ρ ≤ 3) (h : Competitor sphericalPower e)
    (hw : early e t ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (e n).Mg (1/t n)-(e n).Mg ρ ≤ K*t n*scaleLog (t n) := by
  obtain ⟨B,hB,hb⟩ := gain_rate c hρ hm h hw
  obtain ⟨C,hC,hc⟩ := finite_gain
  have ha := c.cold.mul_const ρ
  rw [zero_mul] at ha
  refine ⟨B/C,by positivity,?_⟩
  filter_upwards [hb,hm,ha.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn hn' hu
  have ht := scale_pos c.scale n
  have hf := (hc _ _ _ ht hρ hn' hu.le).trans hn
  apply le_of_mul_le_mul_left _ (mul_pos hC ht)
  exact hf.trans_eq (by field_simp)

theorem wall_order (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hm : ∀ᶠ n in atTop, (e n).Mg ρ ≤ 3) (h : Competitor sphericalPower e)
    (hw : early e t ρ) :
    Inner.WallOrder e t (fun n => actual (e n) (t n) ρ)
      (fun n => actual (reference (e n).τ) (t n) ρ) ρ :=
  shift_lower c hρ (c.cut_rate h (coarse hρ c hm hw))

end HawkingRadiation.FixedWall
