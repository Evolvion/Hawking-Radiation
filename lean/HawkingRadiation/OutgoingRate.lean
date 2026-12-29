import HawkingRadiation.OutgoingData

/-! # The phase error times the logarithm tends to zero -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Density Transfer

open Window
variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ}

theorem root_log (c : CoreLimit e t) :
    Tendsto (fun n => √(t n)*scaleLog (t n)) atTop (𝓝 0) := by
  have hh := (c.log_small 2).sqrt
  rw [sqrt_zero] at hh
  refine hh.congr' ?_
  filter_upwards [c.log_one] with n hn
  rw [sqrt_mul (scale_pos c.scale n).le,sqrt_sq (zero_le_one.trans hn)]

theorem Trace.rate (h : Trace f t ρ) (c : CoreLimit e t)
    (hm : Tendsto (fun n => |(f n).Mg ρ-muStar| * scaleLog (t n)) atTop (𝓝 0))
    (hg : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (f n).Mg (1/t n)-(f n).Mg ρ ≤ K*t n*scaleLog (t n)) :
    Tendsto (fun n => tolerance (f n) (t n) ρ * scaleLog (t n)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hh⟩ := hg
  have hu := ((hm.const_mul 16).add ((c.log_small 2).const_mul (8*K))).add
    ((root_log c).const_mul 2)
  simp only [mul_zero,add_zero] at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [c.log_one] with n hn
    have hl := zero_le_one.trans hn
    have hd := deviation_nonneg (f n) (t n) ρ
    unfold tolerance
    positivity
  filter_upwards [c.log_one,h.window,hh] with n hn hw hd
  have hl := zero_le_one.trans hn
  have he := (f n).optical_mass_mono hw.large.le (hw.large.le.trans hw.wall_inside) hw.wall_inside
  have ha := abs_sub_le ((f n).Mg (1/t n)) ((f n).Mg ρ) muStar
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at ha
  have hs := mul_le_mul_of_nonneg_right (ha.trans (add_le_add_left hd _)) hl
  unfold tolerance deviation
  linarith only [hs]

theorem reference_mass_rate (c : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => |(reference (e n).τ).Mg ρ-muStar| * scaleLog (t n)) atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := reference_rates (ρ:=ρ) (by linarith)
  have hl := c.log_small 1
  simp only [pow_one] at hl
  have hu := ((c.cold.mul hl).const_mul (K*(4*π)^2)).add
    (hl.const_mul (muStar*(4*π)/(2*AStar)))
  simp only [mul_zero,add_zero] at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [c.log_one] with n hn using mul_nonneg (abs_nonneg _) (zero_le_one.trans hn)
  filter_upwards [c.log_one,(cold_scale c.cold c.scale).eventually hk] with n hn hh
  have ht := (e n).temperature.1
  have hm := muStar_pos
  have ha := AStar_pos
  have hd := abs_sub_le ((reference (e n).τ).Mg ρ) (muStar*(1-(e n).τ/(2*AStar))) muStar
  rw [show muStar*(1-(e n).τ/(2*AStar))-muStar = -(muStar*(e n).τ/(2*AStar)) by ring,
    abs_neg,abs_of_pos (by positivity : 0 < muStar*(e n).τ/(2*AStar))] at hd
  refine (mul_le_mul_of_nonneg_right (hd.trans (add_le_add_left hh.2 _))
    (zero_le_one.trans hn)).trans_eq ?_
  rw [c.scale]
  ring

def strong_reference (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Inner.WallData (fun n => reference (e n).τ) (horizonScale ∘ e)
      (fun n => actual (reference (e n).τ) (horizonScale (e n)) ρ) ρ (offset ρ) := by
  have g := trace_reference h.core hρ
  refine g.strong (g.rate h.core (reference_mass_rate h.core hρ) ⟨0,le_rfl,?_⟩)
  filter_upwards [g.window,(cold_scale h.core.cold h.core.scale).eventually
    Angular.reference_matching] with n hn hu
  obtain ⟨δ,μ,hh⟩ := hu
  have hr : 6 ≤ ρ := by linarith
  rw [matched_mass hh (hr.trans hn.wall_inside),matched_mass hh hr,sub_self,zero_mul,zero_mul]

def strong_data (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ)
    (he : early e (horizonScale ∘ e) ρ) :
    Inner.WallData e (horizonScale ∘ e)
      (fun n => actual (e n) (horizonScale (e n)) ρ) ρ (offset ρ) := by
  have g := trace_actual h hρ
  have hm := g.window.mono fun _ hn => hn.mass
  have hr := h.core.cut_rate h (coarse hρ h.core hm he)
  have hl := (mass_rate h.core hρ hr).add (reference_mass_rate h.core hρ)
  rw [zero_add] at hl
  refine g.strong (g.rate h.core ?_ (slow_mass h.core hρ hm h he))
  refine tendsto_const_nhds.squeeze' hl ?_ ?_
  · filter_upwards [h.core.log_one] with n hn using mul_nonneg (abs_nonneg _) (zero_le_one.trans hn)
  filter_upwards [h.core.log_one] with n hn
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (zero_le_one.trans hn)

end HawkingRadiation.FixedWall
