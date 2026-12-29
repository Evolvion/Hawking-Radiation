import HawkingRadiation.FlightLoss
import HawkingRadiation.WallCost

/-! # The optical flight on a fixed radial interval

Averaging the nonnegative phase over scaled frequencies in [1,2]
controls the whole flight from the outer endpoint to the moving wall.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {e : Exterior} {k t r x y ρ : ℝ}

def window (e : Exterior) (t ρ x y k : ℝ) :=
  ∫ r in x..y, sin (k*e.flight t ρ (max x r))^2

theorem window_eq (e : Exterior) (t ρ k : ℝ) (hxy : x ≤ y) :
    window e t ρ x y k = ∫ r in x..y, sin (k*e.flight t ρ r)^2 := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hxy]
  intro r hr
  simp only [max_eq_right hr.1]

theorem clipped_cont (e : Exterior) (t : ℝ) (hx : 1 < x) (hρ : 1 < ρ) :
    Continuous (fun r => e.flight t ρ (max x r)) :=
  (e.flight_continuous t hρ).comp_continuous (continuous_const.max continuous_id)
    (fun _ => hx.trans_le (le_max_left _ _))

theorem window_cont (e : Exterior) (t y : ℝ) (hx : 1 < x) (hρ : 1 < ρ) :
    Continuous (window e t ρ x y) := by
  have hc := clipped_cont e t hx hρ
  unfold window
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  simp only [Function.uncurry_def]
  exact (Real.continuous_sin.comp (continuous_fst.mul (hc.comp continuous_snd))).pow 2

theorem window_bounds (e : Exterior) (t k : ℝ) (hx : 1 < x) (hxy : x ≤ y) (hρ : 1 < ρ) :
    window e t ρ x y k ∈ Icc 0 (y-x) := by
  have hc := clipped_cont e t hx hρ
  have hi : Continuous (fun r => sin (k*e.flight t ρ (max x r))^2) := by fun_prop
  constructor
  · exact intervalIntegral.integral_nonneg hxy fun _ _ => sq_nonneg _
  · have hh := intervalIntegral.integral_mono_on (μ := volume) hxy
      (hi.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
      (fun r _ => sin_sq_le_one _)
    simpa only [window, intervalIntegral.integral_const, smul_eq_mul, mul_one] using hh

theorem window_average (ht : 0 < t) (hx : 1 < x) (hxy : x ≤ y) (hy : y ≤ ρ) :
    (y-x) * (min 1 (e.flight t ρ y ^ 2) / 36) ≤ ∫ k in (1:ℝ)..2, window e t ρ x y k := by
  have hρ := (hx.trans_le hxy).trans_le hy
  have hc := clipped_cont e t hx hρ
  let f (k r : ℝ) := sin (k*e.flight t ρ (max x r))^2
  have hf : Continuous (Function.uncurry f) := by
    simp only [f, Function.uncurry_def]
    exact (Real.continuous_sin.comp (continuous_fst.mul (hc.comp continuous_snd))).pow 2
  have hh : Continuous (fun r => ∫ k in (1:ℝ)..2, f k r) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    simp only [f, Function.uncurry_def]
    exact (Real.continuous_sin.comp (continuous_snd.mul (hc.comp continuous_fst))).pow 2
  have he : (∫ k in (1:ℝ)..2, window e t ρ x y k) =
      (∫ r in x..y, ∫ k in (1:ℝ)..2, f k r) :=
    intervalIntegral_intervalIntegral_swap
      ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  rw [he, ← smul_eq_mul, ← intervalIntegral.integral_const]
  apply intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hh.intervalIntegrable _ _)
  intro r hr
  have hp := e.flight_nonneg ht (hx.trans_le hxy) hy
  have hl := (e.flight_strictAnti ht hρ).antitoneOn (mem_Ioi.mpr (hx.trans_le hr.1))
    (mem_Ioi.mpr (hx.trans_le hxy)) hr.2
  unfold f
  simp only [max_eq_right hr.1]
  exact (div_le_div_of_nonneg_right
    (min_le_min_left 1 (pow_le_pow_left₀ hp hl 2)) (by norm_num)).trans (sin_average (hp.trans hl))


def bandWeight := 15/π^4 / exp 2

theorem bandWeight_pos : 0 < bandWeight := by unfold bandWeight; positivity

theorem bandWeight_lower (hk : k ∈ Ioc (1:ℝ) 2) : bandWeight ≤ weight k := by
  have hk₀ := zero_lt_one.trans hk.1
  have hp := Spectrum.exp_sub_one_pos hk₀
  have he : 1/exp 2 ≤ Spectrum.p k := by
    unfold Spectrum.p
    exact div_le_div₀ (by positivity) (one_le_pow₀ hk.1.le) hp
      (by linarith [Real.exp_le_exp.mpr hk.2])
  unfold bandWeight weight
  apply le_trans (b := 15/π^4 * Spectrum.p k) _ (le_of_eq (by ring))
  exact (le_of_eq (by ring : 15/π^4 / exp 2 = 15/π^4 * (1/exp 2))).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem window_integrable (e : Exterior) (t : ℝ) (hx : 1 < x) (hxy : x ≤ y) (hρ : 1 < ρ) :
    IntegrableOn (fun k => window e t ρ x y k * weight k) (Ioi 0) := by
  refine Integrable.mono' (HawkingRadiation.weight_integrable.const_mul (y-x))
    ((window_cont e t y hx hρ).aestronglyMeasurable.mul
      HawkingRadiation.weight_integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hu := window_bounds e t k hx hxy hρ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 (weight_pos hk).le)]
  exact mul_le_mul_of_nonneg_right hu.2 (weight_pos hk).le

theorem window_lower (ht : 0 < t) (hx : 1 < x) (hxy : x ≤ y) (hy : y ≤ ρ) :
    (bandWeight * ((y-x)/36)) * min 1 (e.flight t ρ y ^ 2) ≤
      ∫ k in Ioi 0, window e t ρ x y k * weight k := by
  have hρ := (hx.trans_le hxy).trans_le hy
  have hi := window_integrable e t hx hxy hρ
  have hs : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
  have he := mul_le_mul_of_nonneg_left (window_average (e := e) ht hx hxy hy) bandWeight_pos.le
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ← integral_const_mul] at he
  refine (le_trans (le_of_eq (by ring)) he).trans ?_
  refine le_trans (integral_mono_ae
    ((((window_cont e t y hx hρ).integrableOn_Icc).mono_set Ioc_subset_Icc_self).const_mul
      bandWeight) (hi.mono_set hs) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    exact (mul_le_mul_of_nonneg_right (bandWeight_lower hk)
      (window_bounds e t k hx hxy hρ).1).trans_eq (mul_comm _ _)
  · apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact mul_nonneg (window_bounds e t k hx hxy hρ).1 (weight_pos hk).le
    · exact Eventually.of_forall fun _ h => hs h

end HawkingRadiation.Transfer
