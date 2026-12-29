import HawkingRadiation.HeatTransform
import HawkingRadiation.HeatLeadPlanck
import HawkingRadiation.TinyWall

/-! # Sampling the positive heat diagonal at every fixed radius -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

structure Sample (J : ℕ → ℕ) (D : ℕ → ℝ → ℝ)
    (G K : ℕ → ℝ → ℝ → ℝ) : Prop where
  transform : ∀ n b, dyad (J n) ≤ b → Heat.Transform (G n b) (K n b)
  bound : ∀ b : ℝ, 0 < b → ∀ L U ε : ℝ, 0 < L → L ≤ U → 0 < ε →
    ∀ᶠ n in atTop, ∀ u ∈ Icc L U, K n b u ≤ Heat.diagonal (D n) u + ε

end HawkingRadiation.Leading
