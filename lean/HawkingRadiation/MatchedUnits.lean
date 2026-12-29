import HawkingRadiation.LeadingCanonical
import HawkingRadiation.MatchedIntegrated

/-! # The logarithm in dimensionless temperature units -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

/-- Radial time offset. The temperature occurs in the subtraction. -/
def offset (e : Exterior) (δ : ℝ) :=
  (∫ x in Ioi (2:ℝ), 1/(e.g x*x^2)) - log (1+δ)/e.τ

theorem shift_eq (e : Exterior) (δ : ℝ) :
    shift e (horizonScale e) δ = offset e δ := by
  have ht := e.temperature.1
  rw [shift,ReferenceWave.start,horizonScale,offset]
  congr 1
  field_simp

def approximation (e : Exterior) (δ μ : ℝ) :=
  1 + horizonScale e*HawkingRadiation.cost Support.seriesMoment μ (e.A 1) +
    Finite.kappa μ (e.A 1) (offset e δ) 0*e.τ^2*log (1/e.τ)

theorem temperature_scale (e : Exterior) : e.τ = 4*π*horizonScale e :=
  (mul_div_cancel₀ _ (by positivity : (4:ℝ)*π ≠ 0)).symm

def coefficientBound (b σ : ℝ) := 5/21*(11*b^2/6 + Inner.c₀ σ 1/2)

def sphericalError (b σ : ℝ) (C : ℝ → ℝ) :=
  logError b σ C/(4*π)^2 + coefficientBound b σ*log (4*π)

namespace Control

variable {σ : ℝ} {C : ℝ → ℝ} (g : Control e (horizonScale e) b δ σ C)
    (h : Profile e α β b δ μ)
include g h

theorem coefficient :
    |Finite.kappa μ (e.A 1) (offset e δ) 0| ≤ coefficientBound b σ := by
  have hd := Inner.drift_bound g.positive g.lapse g.shift_bound 1
  rw [shift_eq,Inner.drift,one_pow,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hd
  rw [Finite.kappa,Finite.bPlus,mul_zero,zero_div,sub_zero,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<5/21),coefficientBound]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 11*μ^2/6)]
  linarith only [hd,pow_le_pow_left₀ h.mass_pos.le h.mass_lt.le 2]

theorem spherical (ha : horizonScale e * cut b ≤ 1) :
    |sphericalPower e-approximation e δ μ| ≤ sphericalError b σ C*e.τ^2 := by
  have ht := e.temperature.1
  have hh := g.logarithm h (temperature_scale e) ha (exteriorSpectrum_physical e)
  have he : log (1/horizonScale e) = log (1/e.τ)+log (4*π) := by
    rw [horizonScale,show 1/(e.τ/(4*π)) = 1/e.τ*(4*π) by field_simp,
      log_mul (by positivity) (by positivity)]
  have hs : Spectrum.powerSlope μ (e.A 1)*e.τ =
      horizonScale e*HawkingRadiation.cost Support.seriesMoment μ (e.A 1) := by
    rw [slope_eq_cost,horizonScale]
    ring
  rw [he,hs,shift_eq] at hh
  have hb : logError b σ C * (horizonScale e)^2 = logError b σ C/(4*π)^2 * e.τ^2 := by
    rw [horizonScale,div_pow]; ring
  rw [hb] at hh
  rw [sphericalPower,approximation,sphericalError,abs_le]
  have hp := mul_nonneg (sq_nonneg e.τ) (log_nonneg (by linarith [pi_gt_three] : 1 ≤ 4*π))
  have hl := abs_le.mp (g.coefficient h)
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    mul_le_mul_of_nonneg_right hl.1 hp,mul_le_mul_of_nonneg_right hl.2 hp]

end Control

end HawkingRadiation.Matched
