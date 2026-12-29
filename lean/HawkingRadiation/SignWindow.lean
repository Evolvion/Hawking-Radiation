import HawkingRadiation.SignSlowBound
import HawkingRadiation.TransitionConclusion

/-! # Enlarging the certified frequency endpoints for the limiting response -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer Real HawkingRadiation.Uniform

variable {a b k : ℝ}

theorem scale_upper : scale < 1/12 := by
  rw [scale,baseScale_eq ⟨zero_lt_one,le_rfl⟩]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [pi_gt_three])

theorem low_segment (ha : 0 ≤ a) (hab : a ≤ b) (hb : scale*b ≤ 1/10000) :
    ‖∫ k in Ioc a b, spectral k‖ ≤ 40*b^3/3 := by
  have hi : IntervalIntegrable (fun k : ℝ => k^2) volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  refine (norm_integral_le_of_norm_le (hi.1.const_mul 40) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    exact spectral_low (ha.trans_lt hk.1)
      ((mul_le_mul_of_nonneg_left hk.2 scale_pos.le).trans hb)
  rw [integral_const_mul,← intervalIntegral.integral_of_le hab,integral_pow]
  norm_num
  linarith only [show 0 ≤ a^3 by positivity]

theorem low_replay (ha : 0 ≤ a) (hab : a ≤ b) (hb : scale*b ≤ 1/16384) :
    ‖∫ k in Ioc a b, spectral k‖ < 7/10^9 := by
  have hc : b ≤ 13/16384 := by
    have hh := mul_le_mul_of_nonneg_right scale_lower.le (ha.trans hab)
    linarith only [hh,hb]
  have hs := pow_le_pow_left₀ (ha.trans hab) hc 3
  exact lt_of_le_of_lt (low_segment ha hab (by linarith only [hb])) (by linarith)

theorem spectral_major (hk : 0 < k) :
    ‖spectral k‖ ≤ 11 * (budget scale k * weight k) := by
  refine (norm_integral_le_of_norm_le (envelope_integrable.const_mul
    (budget scale k * weight k)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have ht := scale_pos
    have hw := weight_pos hk
    have hu := zero_lt_one.trans (show 1 < r from hr)
    have hv := budget_pos ht hk
    have hh : scale ≤ √scale :=
      le_sqrt_of_sq_le (by nlinarith [scale_le_one])
    have hn := tangent_envelope hr
    have ha := (baseModes 1).atCut_bound (baseModes 1) hk (onExterior hr)
    change |(baseModes 1).atCut (baseModes 1) k (scale*r)| ≤ budget scale k / √(scale*r) at ha
    rw [sqrt_mul ht.le] at ha
    rw [integrand,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul hh ha (abs_nonneg _) (sqrt_nonneg _)) (abs_nonneg _)) hw.le).trans ?_
    have hs := sqrt_pos.mpr ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    field_simp
    exact le_rfl
  rw [integral_const_mul,envelope_integral,mul_comm]

theorem high_major_refined (hk : 42 < k) : ‖spectral k‖ ≤ highMajor k/2000 := by
  have hp : 0 < k := by linarith
  have hu : 6 ≤ √k := le_sqrt_of_sq_le (by linarith)
  have he : budget scale k ≤ 150000/k := by
    refine (budget_mono (by norm_num : (0:ℝ) < 1/13) hp scale_lower.le).trans ?_
    unfold budget
    field_simp
    nlinarith only [hk,mul_le_mul_of_nonneg_left hu hp.le]
  have hw : weight k ≤ k^3*exp (-k)/6 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3100*k)
    refine (ColdWall.high_major (by linarith : 26 ≤ k)).trans ?_
    linarith only [show 0 ≤ k^4*exp (-k) by positivity]
  have h₁ : k ≤ 42*exp ((k-42)/42) := by linarith [add_one_le_exp ((k-42)/42)]
  have h₂ := pow_le_pow_left₀ hp.le h₁ 2
  rw [mul_pow,← exp_nat_mul] at h₂
  refine (spectral_major hp).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul he hw (weight_pos hp).le (by positivity)) (by norm_num : (0:ℝ) ≤ 11)).trans ?_)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2000)).mpr
  calc
    _ = 550000000 * k^2 * exp (-k) := by field_simp; ring
    _ ≤ 550000000 * (42^2 * exp (↑(2:ℕ) * ((k-42)/42))) * exp (-k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (exp_pos _).le
    _ = highMajor k := by
      unfold highMajor
      rw [← mul_assoc, mul_assoc (550000000*42^2),← exp_add,
        mul_assoc (550000000*42^2),← exp_add]
      norm_num
      ring_nf

private theorem high_mass : (∫ k in Ioi 42, highMajor k) < 1/1000000 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 42
  rw [← exp_nat_mul,Nat.cast_ofNat,mul_one] at he
  unfold highMajor
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-20:ℝ)/21 < 0)]
  have hh : exp (-2)*exp (-20/21*42) = (exp 42)⁻¹ := by rw [← exp_add,← exp_neg]; norm_num
  have h₁ : (exp 42)⁻¹ ≤ ((2.7:ℝ)^42)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  linarith only [hh,h₁]

theorem high_replay {s : Set ℝ} (hs : s ⊆ Ioi 42) :
    ‖∫ k in s, spectral k‖ < 1/2000000000 := by
  have hi : IntegrableOn highMajor (Ioi 42) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20:ℝ)/21 < 0) 42).const_mul _
  have hn : ∀ᵐ k ∂volume.restrict (Ioi (42:ℝ)), 0 ≤ highMajor k := by
    filter_upwards with k
    unfold highMajor
    positivity
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le ((hi.mono_set hs).div_const 2000) ?_) ?_
  · have hh : ∀ᵐ k ∂volume.restrict s, k ∈ Ioi (42:ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hh] with k hk using high_major_refined hk
  rw [integral_div]
  have hx := setIntegral_mono_set hi hn (Eventually.of_forall hs)
  linarith only [hx,high_mass]
/-- The compact-band input in the endpoint theorem can be checked on
the shorter interval beginning at the physical frequency 2⁻¹⁴. -/
theorem band_interval_error (ha : cutoff ≤ a) (hl : scale*a ≤ 1/16384) (hb : 42 ≤ b) :
    |band - ∫ k in a..b, spectral k| < 8/10^9 := by
  have hc : a ≤ 42 := by
    have hh := mul_le_mul_of_nonneg_right scale_lower.le (cutoff_pos.le.trans ha)
    linarith
  have hi {x : ℝ} (hx : 0 ≤ x) : IntegrableOn spectral (Ioi x) :=
    spectral_integrable.mono_set (Ioi_subset_Ioi hx)
  have he {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : IntervalIntegrable spectral volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      ((hi hx).mono_set Ioc_subset_Ioi_self)
  have h₁ := he cutoff_pos.le ha
  have h₂ := he (cutoff_pos.le.trans ha) hc
  have h₃ := he (by norm_num) hb
  rw [band,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ha.trans hc),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₂ h₃,
    add_comm (∫ x in a..42, spectral x),add_sub_add_right_eq_sub, intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le hb,← Real.norm_eq_abs]
  exact lt_of_le_of_lt (norm_sub_le ..) ((add_lt_add (low_replay cutoff_pos.le ha hl)
    (high_replay Ioc_subset_Ioi_self)).trans (by norm_num))

theorem band_of_interval (ha : cutoff ≤ a) (hl : scale*a ≤ 1/16384) (hb : 42 ≤ b)
    (h : (∫ k in a..b, spectral k) ≤ -27008/10^9) : band ≤ -27/1000000 := by
  linarith only [h,(abs_lt.mp (band_interval_error ha hl hb)).2]

end HawkingRadiation.Response.Endpoint
