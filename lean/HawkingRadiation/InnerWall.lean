import HawkingRadiation.DensityCoreTest
import HawkingRadiation.GeometricRate
import HawkingRadiation.ReferenceWaveDenominator

/-! # Outgoing data needed for the two-term inner calculation

All conditions below concern only the outgoing solution at R=tρ.
The second component is divided by ρ² in the harmonic coordinate.
The two small-frequency contributions are combined in one nonnegative
integral. There is no transmission or incoming-wave bound in this input.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Transfer Density

def band (b t : ℝ) := Icc (b * √t) (6 * scaleLog t)

def pole (t k : ℝ) := t + min 1 (t^4/k^2)

def low (b t : ℝ) (N : ℝ → ℝ) :=
  ∫ k in Ioc 0 (b * √t), pole t k * (N k * HawkingRadiation.weight k)

/-- A single-frequency disk estimate. The imaginary part is already
fixed exactly by outgoing flux. -/
structure Disk (t ρ π₀ k N b C δ : ℝ) (M : ℂ) : Prop where
  bounded : b * √t ≤ k → N ≤ C
  density : k ∈ band b t → |N-1| ≤ C*t*(k+1/k^2)
  centre : k ∈ band b t → |M.re/ρ^2-k*t*π₀| ≤ C*k^2*t^2 + k*t*δ
  tiny : k < b * √t → |M.re| + |M.im| ≤ C*(k*t + t^4/k^2)

/-- The input for one sequence, either the actual exterior or the
smooth reference at the same temperatures. -/
structure WallData (e : ℕ → Exterior) (t : ℕ → ℝ) (N : ℕ → ℝ → ℝ) (ρ π₀ : ℝ) where
  b : ℝ
  C : ℝ
  δ : ℕ → ℝ
  bpos : 0 < b
  Cpos : 1 ≤ C
  nonneg : ∀ᶠ n in atTop, 0 ≤ δ n
  rate : Tendsto (fun n => δ n * scaleLog (t n)) atTop (𝓝 0)
  finite : ∀ᶠ n in atTop, FinitePower (N n)
  compact : ∀ k > 0, Tendsto (fun n => (N n k-1)/t n) atTop (𝓝 (π*muStar*k))
  small : Tendsto (fun n => low b (t n) (N n)/(t n)^2) atTop (𝓝 0)
  disk : ∀ᶠ n in atTop, ∀ k > 0, ∃ P : Solution (thermal (e n) (t n)) k (Ioi (t n)),
    Outgoing P ∧ N n k = P.N (t n*ρ) ∧
      Disk (t n) ρ π₀ k (N n k) b C (δ n) (P.M (t n*ρ))

def WallOrder (e : ℕ → Exterior) (t : ℕ → ℝ) (N Nr : ℕ → ℝ → ℝ) (ρ : ℝ) :=
  Lower (fun n => (luminosity (N n) - luminosity (Nr n) -
    t n*Support.seriesMoment*((e n).Mg ρ-(reference (e n).τ).Mg ρ))/(t n)^2) 0

end HawkingRadiation.Inner
