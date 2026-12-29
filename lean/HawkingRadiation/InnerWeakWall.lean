import HawkingRadiation.InnerWall

/-! # Outgoing data before the logarithmic stability rate

The real disk centre is allowed a first-order error. For a lower
comparison one uses its geometric sign, and for the reference the
first moment of the RN throat compensates the larger error.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Transfer Density

structure WeakWallData (e : ℕ → Exterior) (t : ℕ → ℝ) (N : ℕ → ℝ → ℝ) (ρ π₀ : ℝ) where
  b : ℝ
  C : ℝ
  δ : ℕ → ℝ
  bpos : 0 < b
  Cpos : 1 ≤ C
  nonneg : ∀ᶠ n in atTop, 0 ≤ δ n
  bound : ∀ᶠ n in atTop, δ n ≤ C
  finite : ∀ᶠ n in atTop, FinitePower (N n)
  compact : ∀ k > 0, Tendsto (fun n => (N n k-1)/t n) atTop (𝓝 (π*muStar*k))
  small : Tendsto (fun n => low b (t n) (N n)/(t n)^2) atTop (𝓝 0)
  disk : ∀ᶠ n in atTop, ∀ k > 0, ∃ P : Solution (thermal (e n) (t n)) k (Ioi (t n)),
    Outgoing P ∧ N n k = P.N (t n*ρ) ∧
      Disk (t n) ρ π₀ k (N n k) b C (δ n) (P.M (t n*ρ)) ∧
      (k ∈ band b (t n) → -C*k^2*(t n)^2 ≤ (P.M (t n*ρ)).re/ρ^2)

end HawkingRadiation.Inner
