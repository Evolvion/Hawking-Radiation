import HawkingRadiation.TraceColdGeometry
import HawkingRadiation.TraceWindow
import HawkingRadiation.AngularCanonical

/-! # A band above the thermal scale with a nonvanishing gain -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

variable {f : Exterior} {e : ℕ → Exterior}

/-- A physical frequency band fixed independently of the temperature. -/
def horizonBand := Ioc (0.0001 : ℝ) 100

theorem band_gain (hf : f.regularOutside) (hd : 0.003 < geometricDeficit f) :
    0.001 < ∫ w in horizonBand, gain f w := by
  refine lt_of_lt_of_le ?_ (window hf (by norm_num : (0:ℝ) < 0.0001)
    (by norm_num) (by norm_num : (0.0001:ℝ) ≤ 100) (fun _ hk => charged_high_log_bound f.temperature hk))
  have hp : (3.14:ℝ) < π := by linarith only [pi_gt_d20]
  linarith only [low_numeric,mul_lt_mul_of_pos_right hp (by norm_num : (0:ℝ) < 0.003),
    mul_lt_mul_of_pos_left hd pi_pos]

theorem band_increase (hf : f.regularOutside) (hd : 0.003 < geometricDeficit f) :
    ∃ᵐ w ∂volume.restrict horizonBand,
      probability₀ (Charged.exterior f.τ) (w/horizonScale f) < probability₀ f (w/horizonScale f) := by
  intro hn
  have hh : (∫ w in horizonBand, gain f w) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hn,ae_restrict_mem (show MeasurableSet horizonBand from measurableSet_Ioc)]
      with w h hw
    have hp : 0 < w := lt_trans (by norm_num : (0:ℝ) < 0.0001) hw.1
    have hk := div_pos hp (horizonScale_pos f)
    have hc := (probability₀_mem (Charged.exterior f.τ) hk).1
    rw [gain_eq _ hp]
    exact log_nonpos (div_pos (probability₀_mem f hk).1 hc).le
      ((div_le_one hc).mpr (le_of_not_gt h))
  linarith only [hh,band_gain hf hd]

variable (h : Cold e) (hr : ∀ᶠ n in atTop, (e n).regularOutside)
  (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
include h hr he

theorem cold_gain_limit :
    Tendsto (fun n => ∫ w in Ioi 0, gain (e n) w) atTop (𝓝 (π/2 * coldTraceDeficit)) := by
  refine ((cold_deficit_limit h he).const_mul (π/2)).congr' ?_
  filter_upwards [hr] with n hn using (gain_integral hn).symm

/-- The compensating increase cannot escape to zero or infinite
horizon frequency, even when the optimizing geometries vary arbitrarily. -/
theorem cold_band_gain :
    ∀ᶠ n in atTop, 0.001 < ∫ w in horizonBand, gain (e n) w := by
  filter_upwards [hr,cold_gap h he] with n hn hd using band_gain hn hd

theorem cold_band_increase :
    ∀ᶠ n in atTop, ∃ᵐ w ∂volume.restrict horizonBand,
      probability₀ (Charged.exterior (e n).τ) (w/horizonScale (e n)) <
        probability₀ (e n) (w/horizonScale (e n)) := by
  filter_upwards [hr,cold_gap h he] with n hn hd using band_increase hn hd

omit he in
theorem total_cold_band_gain
    (ht : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar)) :
    ∀ᶠ n in atTop, 0.001 < ∫ w in horizonBand, gain (e n) w :=
  cold_band_gain h hr (h.spherical_limit (.of_forall fun n => Angular.power_ge (e n)) ht)

end HawkingRadiation.Uniform.Trace
