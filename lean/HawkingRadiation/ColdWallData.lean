import HawkingRadiation.FixedWall

/-! # Common notation for the finite reflecting-wall estimate -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

def denom (a c₀ c₂ k : ℝ) := 1+a^2*(c₀+c₂*k^2*(1+k^2/50))
def discounted (N : ℝ → ℝ) (a c₀ c₂ : ℝ) :=
  ∫ k in Ioi 0, N k/denom a c₀ c₂ k * weight k

def gainSpectrum (a : ℝ) := FixedWall.density (schwarzschild (0.65*a)) (0.65*a) a

def wallSpectrum (e : Exterior) (t a : ℝ) := FixedWall.density (thermal e t) t a

variable {a t c₀ c₂ k : ℝ} {e : Exterior} {N : ℝ → ℝ}

theorem gain_data (ha : 0 < a) :
    SpectrumData (schwarzschild (0.65*a)) (0.65*a) a (gainSpectrum a) :=
  FixedWall.spec (Schwarzschild.speed (by positivity)) (by linarith)

theorem wall_data (ht : 0 < t) (ha : t < a) :
    SpectrumData (thermal e t) t a (wallSpectrum e t a) :=
  FixedWall.spec (thermal_speed e ht) ha

theorem denom_ge (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (a k : ℝ) : 1 ≤ denom a c₀ c₂ k :=
  le_add_of_nonneg_right (by positivity)

theorem denom_pos (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (a k : ℝ) : 0 < denom a c₀ c₂ k :=
  zero_lt_one.trans_le (denom_ge h₀ h₂ a k)

theorem discounted_integrable (hi : FinitePower N) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (a : ℝ) :
    IntegrableOn (fun k => N k/denom a c₀ c₂ k * weight k) (Ioi 0) := by
  have hm : Measurable (denom a c₀ c₂) := by unfold denom; fun_prop
  have he : (fun k => N k/denom a c₀ c₂ k * weight k) =
      fun k => (N k*weight k)/denom a c₀ c₂ k := by funext k; ring
  rw [he]
  refine hi.norm.mono' ((hi.aestronglyMeasurable.aemeasurable.div hm.aemeasurable).aestronglyMeasurable) ?_
  filter_upwards with k
  rw [norm_div,Real.norm_of_nonneg (denom_pos h₀ h₂ a k).le]
  exact div_le_self (norm_nonneg _) (denom_ge h₀ h₂ a k)

end HawkingRadiation.Uniform.ColdWall
