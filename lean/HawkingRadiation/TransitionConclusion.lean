import HawkingRadiation.TransitionBandHigh
import HawkingRadiation.TransitionBandLow
import HawkingRadiation.TransitionRigidity

/-! # From a single compact-band sign to a whole interval of temperatures -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer HawkingRadiation.Uniform
variable {k r : ℝ}

/-- The only numerical hypothesis used for the endpoint exclusion. -/
def band : ℝ := ∫ k in Icc cutoff 42, spectral k

theorem band_error : |lapsePrice 1 radius - band| < 2/1000000 := by
  have hc : cutoff < 42 := lt_of_le_of_lt cutoff_small (by norm_num)
  have hi := spectral_integrable.mono_set (Ioi_subset_Ioi cutoff_pos.le)
  have hh := hi.mono_set (Ioi_subset_Ioi hc.le)
  rw [← spectral_eq,← intervalIntegral.integral_interval_add_Ioi spectral_integrable hi,
    ← intervalIntegral.integral_interval_add_Ioi hi hh,
    intervalIntegral.integral_of_le cutoff_pos.le,intervalIntegral.integral_of_le hc.le,
    band,integral_Icc_eq_integral_Ioc,add_left_comm,add_sub_cancel_left,← Real.norm_eq_abs]
  exact lt_of_le_of_lt (norm_add_le ..) ((add_lt_add low_integral high_integral).trans_eq
    (by norm_num))

theorem negative_of_band (h : band ≤ -27/1000000) : lapsePrice 1 radius < 0 := by
  linarith only [h,(abs_lt.mp band_error).2]

/-- Every temperature sufficiently close to one from below admits arbitrarily
small smooth descent within the prescribed annulus containing the test radius. -/
theorem descent_of_band (h : band ≤ -27/1000000) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) (hs : radius ∈ Icc a b) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1, ∀ η : ℝ, 0 < η →
      ∃ e : Exterior, Layer.Smooth e ∧ e.asymptotic ∧ Localized e a b ∧ e.τ = τ ∧
        0 < size e a b ∧ size e a b < η ∧ sphericalPower e < Charged.power τ :=
  endpoint_descent ha hab hs (negative_of_band h)

theorem exclusion_of_band (h : band ≤ -27/1000000) :
    (∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1,
      classPower Exterior.asymptotic sphericalPower τ < Charged.power τ) ∧
    classPower Exterior.asymptotic sphericalPower 1 = Charged.power 1 :=
  ⟨terminal_interval radius_gt (negative_of_band h), maximal_infimum⟩

/-- In particular, a universal final threshold strictly below one is impossible. -/
theorem no_threshold (h : band ≤ -27/1000000) :
    ¬ ∃ d ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo d 1,
      Charged.power τ ≤ classPower Exterior.asymptotic sphericalPower τ := by
  rintro ⟨d,hd,hu⟩
  obtain ⟨c,hc,hv⟩ := (exclusion_of_band h).1
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hc.2 hd.2)
  exact (hv x ⟨(max_lt_iff.mp hx).1,hx'⟩).not_ge (hu x ⟨(max_lt_iff.mp hx).2,hx'⟩)

end HawkingRadiation.Response.Endpoint
