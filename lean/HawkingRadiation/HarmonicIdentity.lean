import HawkingRadiation.HarmonicInner
import HawkingRadiation.HarmonicOuterLimit
import HawkingRadiation.ReferenceWaveClosed

/-! # The geometric coefficient is the two-ended harmonic moment -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open HawkingRadiation.Finite

/-- Both regularizations are taken with the same harmonic cutoff.
This accounts for the nonzero constants at the two ends. -/
theorem static_eq : geometric muStar AStar bStar limitSpeed = joint muStar AStar harmonicMoment := by
  have hh := (OuterEnd.limit.add_const (shell (lead limitSpeed 12) (lead limitSpeed 2))).add
    InnerEnd.limit
  have hw := (moment_limit.const_mul 2).sub_const (2+2*(cPlus muStar+cMinus AStar))
  have he := tendsto_nhds_unique_of_eventuallyEq hh hw (by
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hu := zero_lt_one.trans_le hs
    have h₁ := lead_positive (r:=12) (by norm_num)
    have h₂ := lead_positive (r:=2) le_rfl
    have hd := shell_unit hs
    rw [← shell_add (one_div_pos.mpr hu) h₂ hu,
      ← shell_add (one_div_pos.mpr hu) h₁ h₂] at hd
    linarith only [hd])
  rw [middle_shell] at he
  unfold cPlus cMinus at he
  unfold joint
  change OuterEnd.base + Inner.edgePart limitSpeed 1 + InnerEnd.base - 2 = _
  linarith only [he]

/-- The finite Planck coefficient computed from physical waves is the
closed coefficient obtained from the two-ended harmonic moment. -/
theorem finiteStar_eq : finiteStar = gammaStar bStar harmonicMoment :=
  finiteStar_of_joint static_eq

theorem physical_regularization :
    ScatteringExpansion (fun τ => luminosity (HawkingRadiation.Uniform.exteriorSpectrum (reference τ)))
      muStar AStar bStar 0 harmonicMoment := regularized static_eq

theorem spectral_remainder {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => densityError harmonicMoment τ k) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  error_limit static_eq hk

theorem planck_remainder :
    Tendsto (fun τ => ∫ k in Ioi 0, |densityError harmonicMoment τ k| * weight k)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  error_planck static_eq

end HawkingRadiation.ReferenceWave
