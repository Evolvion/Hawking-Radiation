import HawkingRadiation.SlabPlanck
import HawkingRadiation.TinyCompact

/-! # Resolvent data for thermal compactness

Here G b x is the full diagonal at the sampling radius b, Φ b x
is the left Neumann field normalized to one at a, and d is a fixed
outer cut. The model agrees with the actual medium up to d. Its
two diagonals are S at d and M with the left interval removed.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading
open Heat Heat.Slab

def flat (d x : ℝ) := 1/(d*(1+sqrt x*d))
def delay (Φ : ℝ → ℝ → ℝ) (d x : ℝ) := (1/Φ d x)^2
def residual (Φ G : ℝ → ℝ → ℝ) (b d x : ℝ) :=
  (Φ b x / Φ d x)^2 * G d x

structure Split (a d B θ : ℝ) (Φ G : ℝ → ℝ → ℝ) (S M : ℝ → ℝ) : Prop where
  start : ∀ x, 0 < x → Φ a x = 1
  left : ∀ b ∈ Icc a d, CM (fun x => G b x - residual Φ G b d x)
  pole : ∀ x, 0 < x → G d x ≤ 1/(sqrt x*d^2)
  diagonal : CM (G d)
  passed : CM (delay Φ d)
  reflected : CM S
  order : CM (fun x => residual Φ G a d x - delay Φ d x * S x)
  larger : CM (fun x => M x - flat d x)
  gain : θ*amount B*(1/2) ≤ M (low B) - flat d (low B)
  upper : ∀ x, 0 < x → M x - flat d x ≤ θ*amount B
  highBound : M (high B) - flat d (high B) ≤ θ*amount B*(1/128)
  residualCM : ∀ b ∈ Icc a d, CM (residual Φ G b d)

end HawkingRadiation.Leading
