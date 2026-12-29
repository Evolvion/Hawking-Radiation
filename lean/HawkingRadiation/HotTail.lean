import HawkingRadiation.ThermalWindow

/-! # A compact frequency band for the high-temperature comparison

At temperature 9/10 both spectra satisfy the flux bound. Cancelling its
inverse square against the thermal weight controls the low frequencies
by a constant and the high frequencies by the first Boltzmann moment.
Only a comparison on the remaining closed interval is needed.
-/

open Filter Set Real MeasureTheory
noncomputable section

namespace HawkingRadiation.NearHorizon

open HawkingRadiation.Uniform Response

/-- Left endpoint after 66 geometric subdivisions from 32. -/
def bandCutoff : ℝ := 32 * (2/3)^66

theorem bandCutoff_pos : 0 < bandCutoff := by unfold bandCutoff; positivity
theorem bandCutoff_lt : bandCutoff < 32 := by norm_num [bandCutoff]

def waveWindow : ThermalWindow :=
  ⟨bandCutoff,32,τ,bandCutoff_pos,bandCutoff_lt,by norm_num [τ]⟩

def bandPower := waveWindow.middle
def omittedPower := waveWindow.tails

variable {D : ℝ → ℝ}

theorem split_band_power (hD : FinitePower D) :
    luminosity D = bandPower D + omittedPower D := waveWindow.split hD

/-- Analytic remainder used by the finite-band verifier. -/
def tailMajorant := waveWindow.limit

theorem tailMajorant_lt : tailMajorant < 6/10000000000 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 32
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_one] at he
  have h₁ : 60/(π^2*τ^2) ≤ 7.6 := by
    unfold τ
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14)
      (by linarith [pi_gt_d20] : (3.14:ℝ) ≤ π) 2]
  have h₂ : (32+1)/(exp 32 - 1) ≤ (32+1)/(2.7^32 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sub_le_sub_right he 1)
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 32))
  exact lt_of_le_of_lt (mul_le_mul h₁ (add_le_add_right h₂ bandCutoff)
    (add_nonneg bandCutoff_pos.le (div_nonneg (by norm_num [waveWindow]) hp.le)) (by norm_num)) (by norm_num [bandCutoff])

theorem omitted_bound_exact (hD : FinitePower D)
    (hflux : ∀ {k : ℝ}, 0 < k → D k ∈ Ioc (0:ℝ) (1/(4*k^2*t^2))) :
    omittedPower D ∈ Icc (0:ℝ) tailMajorant :=
  waveWindow.flux_bound hD hflux

/-- The two omitted integrals together contribute at most one part in
a billion in the dimensionless luminosity normalization. -/
theorem omitted_bound (hD : FinitePower D)
    (hflux : ∀ {k : ℝ}, 0 < k → D k ∈ Ioc (0:ℝ) (1/(4*k^2*t^2))) :
    omittedPower D ∈ Icc (0:ℝ) (1/1000000000) :=
  Icc_subset_Icc_right (tailMajorant_lt.le.trans (by norm_num)) (omitted_bound_exact hD hflux)

theorem sharp_tail_bound :
    omittedPower sharpSpectrum ∈ Icc (0:ℝ) (1/1000000000) :=
  omitted_bound sharp_integrable sharp_bounds

theorem charged_tail_bound :
    omittedPower (exteriorSpectrum (Charged.exterior (9/10))) ∈ Icc (0:ℝ) (1/1000000000) := by
  refine omitted_bound (exteriorSpectrum_integrable _) ?_
  intro k hk
  have he : (Charged.exterior (9/10)).τ = τ := Charged.temperature (by norm_num)
  let m := modes (Charged.exterior (9/10))
  rw [spectrum_eq he hk, ← value_eq t_pos hk]
  exact value_bounds (m.out hk) (m.inc hk) t_pos hk wall_gt

/-- Charged minus sharp power on the compact band, with common weight. -/
def bandGap : ℝ :=
  ∫ k in Icc bandCutoff 32,
    (exteriorSpectrum (Charged.exterior (9/10)) k - sharpSpectrum k) * weight k

theorem bandGap_eq :
    bandGap = bandPower (exteriorSpectrum (Charged.exterior (9/10))) -
      bandPower sharpSpectrum := by
  have hs : Icc bandCutoff (32:ℝ) ⊆ Ioi 0 := fun _ hk => bandCutoff_pos.trans_le hk.1
  have hi := sharp_integrable
  unfold FinitePower at hi
  unfold bandGap bandPower ThermalWindow.middle
  simp_rw [sub_mul]
  exact integral_sub ((exteriorSpectrum_integrable _).mono_set hs) (hi.mono_set hs)

/-- Since both remainders are nonnegative, the error for the difference
is bounded by the larger of the two tail bounds. -/
theorem bandGap_error :
    |Charged.power (9/10) - sharpPower - bandGap| ≤ 1/1000000000 := by
  rw [Charged.power, Charged.spectrum, sharpPower, bandGap_eq,
    split_band_power (exteriorSpectrum_integrable _), split_band_power sharp_integrable]
  obtain ⟨cl, cu⟩ := charged_tail_bound
  obtain ⟨sl, su⟩ := sharp_tail_bound
  exact abs_le.mpr ⟨by linarith only [cl, su], by linarith only [cu, sl]⟩

theorem sharp_lt_charged_of_band (h : 1/1000000000 < bandGap) :
    sharpPower < Charged.power (9/10) := by
  linarith only [h, (abs_le.mp bandGap_error).1]

/-- A compact-band certificate suffices for the strict infimum comparison
and an admissible smooth witness at exactly the same temperature. -/
theorem charged_comparison_of_band (h : 1/1000000 ≤ bandGap) :
    classPower Exterior.asymptotic sphericalPower (9/10) < Charged.power (9/10) ∧
    ∃ e : Exterior, Layer.Smooth e ∧ e.asymptotic ∧ e.τ = 9/10 ∧
      sphericalPower e < sphericalPower (Charged.exterior (9/10)) :=
  charged_comparison (sharp_lt_charged_of_band ((by norm_num : (1:ℝ)/1000000000 <
    1/1000000).trans_le h))

end HawkingRadiation.NearHorizon
