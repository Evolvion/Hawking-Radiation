import HawkingRadiation.PrecisionMoment
import HawkingRadiation.PrecisionQuantile
import HawkingRadiation.ChargedShape
import HawkingRadiation.SharpExpansion

/-! # Numerical coefficients of the physical expansions -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open ReferenceWave Precision Precision.Harmonic

theorem sigmaStar_interval : sigmaStar ∈ Icc 2.93987722280417 2.93987722280418 := by
  have he : Finite.sigma muStar AStar Finite.meanA = sigmaStar := by
    rw [Finite.meanA,show Finite.zetaFive = Support.zetaFive by rfl,← slope_eq_sigma,slope_eq_cost]
    rfl
  rw [← he]
  exact Finite.sigma_enclosure muStar_interval AStar_interval Finite.meanA_interval

theorem kappaStar_interval : kappaStar bStar ∈ Icc 3.08234659822741 3.08234659822744 :=
  Finite.kappa_enclosure muStar_interval AStar_interval bStar_interval

theorem gammaStar_interval :
    gammaStar bStar harmonicMoment ∈ Icc 4.39597373841765 4.39597373841864 :=
  Finite.gamma_enclosure muStar_interval AStar_interval bStar_interval
    harmonicMoment_interval Finite.meanA_interval Finite.dZero_interval

theorem layer_radii :
    Stability.radius (1/4) ∈ Icc 4.6907862615424335 4.6907862615424340 ∧
    Stability.radius 0 ∈ Icc 5.3590243636196434 5.3590243636196442 := by
  refine ⟨?_,Vacuum.join_r⟩
  rw [xR]
  constructor <;> linarith only [x_endpoint.1,x_endpoint.2]

/-- Every printed decimal coefficient in the first table, rounded to nine places. -/
theorem coefficient_table :
    round (10^9*sigmaStar) = 2939877223 ∧
    round (10^9*kappaStar bStar) = 3082346598 ∧
    round (10^9*gammaStar bStar harmonicMoment) = 4395973738 ∧
    round (10^9*Charged.finiteCoefficient) = 4065806038 := by
  have hh : Charged.finiteCoefficient ∈ Icc 4.06580603759746 4.06580603759747 :=
    Finite.charged_interval
  refine ⟨?_,?_,?_,?_⟩
  · rw [round_eq_iff,mem_Ico]
    push_cast
    constructor <;> linarith only [sigmaStar_interval.1,sigmaStar_interval.2]
  · rw [round_eq_iff,mem_Ico]
    push_cast
    constructor <;> linarith only [kappaStar_interval.1,kappaStar_interval.2]
  · rw [round_eq_iff,mem_Ico]
    push_cast
    constructor <;> linarith only [gammaStar_interval.1,gammaStar_interval.2]
  · rw [round_eq_iff,mem_Ico]
    push_cast
    constructor <;> linarith only [hh.1,hh.2]

open Spectrum Spectrum.Quartile

theorem quartile_table :
    x3/x1 ∈ Icc 2.12185111166573 2.12185111166575 ∧
    widthSlope muStar AStar x1 x3 ∈ Icc 0.00206207667716 0.00206207667717 ∧
    round (10^8*(kappaStar bStar*(R2 x3-R2 x1))) = 37133295 ∧
    round (10^8*((20/7)*(R2 x3-R2 x1))) = 34420246 :=
  ⟨Quartile.ratio,Quartile.linear muStar_interval AStar_interval,
    optimum_round kappaStar_interval,charged_round⟩

end HawkingRadiation
