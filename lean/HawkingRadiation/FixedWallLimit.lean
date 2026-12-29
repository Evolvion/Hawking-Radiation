import HawkingRadiation.FixedWall

/-! # Cancellation of the wall correction

The frequency-integrated cost of the exterior at fixed cut is compared
with the true wall of the smooth family. The sign of the unused heat
comparison is retained. The hypotheses here involve only the geometry.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform ReferenceWave.Outer Density Stability Support

def power (e : Exterior) (t ρ : ℝ) := luminosity (actual e t ρ)

def shift (e : Exterior) (t ρ : ℝ) :=
  power e t ρ - power (reference e.τ) t ρ -
    t*seriesMoment*(e.Mg ρ - (reference e.τ).Mg ρ)

variable {e f : Exterior} {ρ t s : ℝ}

theorem finite_difference (ht : 0 < t) (ha : t*ρ ≤ 1) (hρ : 60 ≤ ρ)
    (he : e.Mg ρ ≤ 3) (hf : f.Mg ρ ≤ 3) :
    |(luminosity (model e t ρ)-luminosity (model f t ρ) -
      t*seriesMoment*(e.Mg ρ-f.Mg ρ))/t^2| ≤
      ρ*|e.Mg ρ-f.Mg ρ| *scaleLog t*|integratedVariation| + 24*t*ρ^3 := by
  have hp : 1 ≤ ρ := by linarith
  have hρ' := zero_lt_one.trans_le hp
  have hh := (model_mass ht hρ he).difference (model_mass ht hρ hf) ha
  have hu : 1+log (1/(t*ρ)) ≤ scaleLog t := by
    unfold scaleLog
    rw [one_div,log_inv,log_mul ht.ne' hρ'.ne',one_div,log_inv]
    linarith only [log_nonneg hp]
  have hl := log_nonneg ((one_le_div (mul_pos ht hρ')).mpr ha)
  have he' : (1+log (1/(t*ρ)))*integratedVariation ≤ scaleLog t*|integratedVariation| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith : 0 ≤ 1+log (1/(t*ρ)))).trans
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  rw [← mul_sub,abs_mul,abs_of_pos ht] at hh
  rw [abs_div,abs_of_pos (sq_pos_of_pos ht),div_le_iff₀ (sq_pos_of_pos ht)]
  rw [show t*seriesMoment*(e.Mg ρ-f.Mg ρ) = seriesMoment*(t*(e.Mg ρ-f.Mg ρ)) by ring]
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left he' (by positivity :
    0 ≤ t*ρ*(t*|e.Mg ρ-f.Mg ρ|))]

theorem calibrated_difference (h : Near e ρ s) (g : Near f ρ s) :
    |e.Mg ρ-f.Mg ρ| ≤ 6*s := by
  have hr : 1 ≤ ρ := by linarith [h.cut]
  have hp := zero_lt_one.trans_le ((e.mass_ge_one hr).trans (e.M_le_Mg hr))
  have hq := zero_lt_one.trans_le ((f.mass_ge_one hr).trans (f.M_le_Mg hr))
  have hh := log_error hp hq h.mass g.mass
  have hd := abs_sub_le (log (e.Mg ρ)) (log frameM) (log (f.Mg ρ))
  rw [abs_sub_comm (log frameM)] at hd
  have hu := h.powers
  linarith only [hd,hh,h.outer,g.outer,hu.2.1,hu.2.2.1,hu.2.2.2.1,h.pos]

section Sequences
variable {e : ℕ → Exterior} {t : ℕ → ℝ} (c : CoreLimit e t)
include c

theorem mass_rate (hρ : 60 ≤ ρ) (hr : CutRate e t ρ) :
    Tendsto (fun n => |(e n).Mg ρ-(reference (e n).τ).Mg ρ| *scaleLog (t n)) atTop (𝓝 0) := by
  have hh := c.log_large.inv_tendsto_atTop.const_mul 6
  rw [mul_zero] at hh
  refine tendsto_const_nhds.squeeze' hh ?_ ?_
  · filter_upwards [c.log_one] with n hn
    exact mul_nonneg (abs_nonneg _) (zero_le_one.trans hn)
  filter_upwards [c.calibrated hρ hr,c.log_one] with n hc hn
  have hp := zero_lt_one.trans_le hn
  refine (mul_le_mul_of_nonneg_right (calibrated_difference hc.1 hc.2) hp.le).trans_eq ?_
  rw [Pi.inv_apply]
  field_simp

theorem model_limit (hρ : 60 ≤ ρ) (hr : CutRate e t ρ) :
    Tendsto (fun n => (luminosity (model (e n) (t n) ρ) -
      luminosity (model (reference (e n).τ) (t n) ρ) -
      t n*seriesMoment*((e n).Mg ρ-(reference (e n).τ).Mg ρ))/(t n)^2) atTop (𝓝 0) := by
  have hh := (((mass_rate c hρ hr).const_mul ρ).mul_const |integratedVariation|).add
    ((c.cold.const_mul 24).mul_const (ρ^3))
  simp only [mul_zero,zero_mul,add_zero] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
  have ha := c.cold.mul_const ρ
  rw [zero_mul] at ha
  filter_upwards [c.calibrated hρ hr,ha.eventually_lt_const zero_lt_one] with n hn hu
  rw [← mul_assoc ρ]
  exact finite_difference (scale_pos c.scale n) hu.le hρ hn.1.mass hn.2.mass

theorem shift_lower (hρ : 60 ≤ ρ) (hr : CutRate e t ρ) :
    Lower (fun n => shift (e n) (t n) ρ/(t n)^2) 0 := by
  apply (Lower.of_tendsto (model_limit c hρ hr)).mono
  have ht := cold_scale c.cold c.scale
  filter_upwards [c.calibrated hρ hr,ht.eventually (reference_model hρ)] with n hn he
  have hp := scale_pos c.scale n
  unfold shift power
  rw [he.2 _ hp]
  exact div_le_div_of_nonneg_right (sub_le_sub
    (sub_le_sub (order hp hρ hn.1.mass) (le_refl _)) (le_refl _)) (sq_nonneg _)

end Sequences
end HawkingRadiation.FixedWall
