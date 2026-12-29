import HawkingRadiation.SecondOrder

/-! # Weighted density error on the common optical interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

def weight (s : ℝ) : ℝ := min 1 (s^2)

def deficit (s₀ χ : ℝ) (h hRef : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi s₀, weight s * max (χ*hRef s - h s) 0

def Weighted (e : ℕ → Exterior) (t s₀ χ : ℕ → ℝ)
    (h hRef : ℕ → ℝ → ℝ) (ρ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    Lower (fun n => (η*t n*excessPos (e n) ρ - deficit (s₀ n) (χ n) (h n) (hRef n))/(t n)^2) 0

end HawkingRadiation.Density
