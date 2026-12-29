import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite and logarithmic coefficients in the low-temperature expansion. The coefficients
use limiting values of the geometry at the ends. -/

noncomputable section
namespace HawkingRadiation.Finite

open MeasureTheory Real Set

def cPlus (μ : ℝ) := 2*μ
def cMinus (A : ℝ) := 4/A
def bPlus (μ ν : ℝ) := 11*μ^2/6 - 4*ν/3
def bMinus (A b : ℝ) := 6/A^2 + cMinus A*b
def h : ℝ := 10/21

/-- Leading coefficient expressed using m = ⟨k / (2π)⟩. -/
def sigma (μ A m : ℝ) := π*m*μ/2 + (3-π*m)/A

def kappa (μ A b ν : ℝ) := 5/21*(bPlus μ ν + bMinus A b)

/-- Finite coefficient, after collecting the contributions from both tails. -/
def gamma (μ A b ν moment m d₀ : ℝ) :=
  let p := cPlus μ
  let q := cMinus A
  ((2*(moment-p-q)-4 + π^2/12*(p^2+q^2-3*p*q))*h
    + 2*(bPlus μ ν + bMinus A b)*(h-d₀)
    - bMinus A b/6 + 9*q^2/8 + 7*π*m/8*q*(p-q))/4

theorem sigma_eq (μ A m : ℝ) :
    sigma μ A m = ((2*π^2*m)*μ + (12*π-2*(2*π^2*m))/A)/(4*π) := by
  unfold sigma
  rw [eq_div_iff (by positivity : 4*π ≠ 0)]
  ring

theorem kappa_eq (μ A b ν : ℝ) :
    kappa μ A b ν = (2*bPlus μ ν*h + 2*bMinus A b*h)/4 := by
  unfold kappa h
  ring

theorem mass_rate (μ A : ℝ) :
    -(μ/(2*A)) = -(cPlus μ*cMinus A)/16 := by
  unfold cPlus cMinus
  rw [div_mul_eq_div_div]
  ring

/-- Cancellation of the shift term with part of the inner quadratic tail. -/
theorem shift_cancel (A b S : ℝ) :
    -2*bMinus A b*S + 2*cMinus A*b*S = -(3/4)*(cMinus A)^2*S := by
  unfold bMinus cMinus
  ring

/-- Unsimplified contributions to four times the coefficient. The terms
involving S and the harmonic shift are still separate. -/
def contributions (μ A b ν moment m d₀ : ℝ) :=
  let p := cPlus μ
  let q := cMinus A
  let S₁ := (3-π*m)/2
  let S₂ := 2*m-π*h/2
  2*π*(-(μ/(2*A)))*m + (2*(moment-p-q)-4)*h
    + 2*bPlus μ ν*(h-d₀) + 2*bMinus A b*(h-(d₀+1/12)-S₁)
    + 2*q*b*S₁ + π/2*p*q*S₂
    + (p^2+q^2)*π^2*h/12
    + q^2*(-1/4 + π^2/4*(5/π*(2/π-m)))

theorem gamma_eq_contributions (μ A b ν moment m d₀ : ℝ) :
    4*gamma μ A b ν moment m d₀ = contributions μ A b ν moment m d₀ := by
  have hc : π^2/4*(5/π*(2/π-m)) = 5*(2-π*m)/4 := by
    field_simp
  unfold contributions gamma
  rw [hc, mass_rate]
  unfold bMinus cMinus
  ring

/-- Integrand of the convergent, joint residual moment. -/
def residual (Hp Hm : ℝ → ℝ) (μ A b ν s : ℝ) :=
  s*(Hp s + Hm s - (cPlus μ+cMinus A)/s - (bPlus μ ν+bMinus A b)/s^2)

def harmonicMoment (Hp Hm : ℝ → ℝ) (μ A b ν : ℝ) :=
  ∫ s in Ioi 1, residual Hp Hm μ A b ν s

/-- The two limiting RN profiles agree under harmonic inversion. -/
def rnProfile (s : ℝ) := (1+1/s)^4-1

theorem rn_outer_profile {s : ℝ} (hs : 0 < s) :
    ((1+1/(1/s))/s)^4-1 = rnProfile s := by
  unfold rnProfile
  field_simp
  ring

theorem rn_residual {s : ℝ} (hs : 0 < s) :
    residual rnProfile rnProfile 2 1 0 1 s =
      8*s^(-2:ℝ) + 2*s^(-3:ℝ) := by
  unfold residual rnProfile cPlus cMinus bPlus bMinus
  rw [Real.rpow_neg hs.le, Real.rpow_neg hs.le, Real.rpow_two,
      show s^(3:ℝ) = s^(3:ℕ) by norm_cast]
  field_simp
  ring

theorem rn_moment : harmonicMoment rnProfile rnProfile 2 1 0 1 = 9 := by
  have h₂ : (-2:ℝ) < -1 := by norm_num
  have h₃ : (-3:ℝ) < -1 := by norm_num
  have h₁ : (0 : ℝ) < 1 := zero_lt_one
  unfold harmonicMoment
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun s hs => rn_residual (h₁.trans (Set.mem_Ioi.mp hs)))]
  rw [integral_add ((integrableOn_Ioi_rpow_of_lt h₂ h₁).const_mul 8)
    ((integrableOn_Ioi_rpow_of_lt h₃ h₁).const_mul 2),
    integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt h₂ h₁, integral_Ioi_rpow_of_lt h₃ h₁]
  norm_num

theorem sigma_RN (m : ℝ) : sigma 2 1 m = 3 := by unfold sigma; ring

theorem kappa_RN : kappa 2 1 0 1 = 20/7 := by
  norm_num [kappa, bPlus, bMinus, cMinus]

theorem gamma_RN (m d₀ : ℝ) :
    4*gamma 2 1 0 1 9 m d₀ = 17 + (22-4*π^2/3)*h - 24*d₀ := by
  unfold gamma bPlus bMinus cPlus cMinus
  ring

end HawkingRadiation.Finite
