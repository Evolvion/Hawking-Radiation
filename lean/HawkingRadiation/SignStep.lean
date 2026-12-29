import HawkingRadiation.SignKernel
import HawkingRadiation.WaveCertEnergy

/-! # Physical equations and trial conditions on an inward unit panel -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

/-- Schwarzschild phase rate in the physical radius. -/
def rate (k x : ℝ) : ℝ := scale*k/(1-1/x)

/-- Row propagation on an inward step. -/
def stepRhs (k r h y : ℝ) (u : Vec) : Vec :=
  (h*rate k (r+h*y)) • J u - (-2*h/(r+h*y)) • D u

/-- A numerical step advances a row and its variation. Both residuals are
bounds over the open panel, and no differentiability at a join is needed. -/
structure Step (k r h : ℝ) (C T : ℝ → Vec) (ε : ℝ) : Prop where
  inward : h < 0
  outside : radius ≤ r+h
  contC : ContinuousOn C (Icc 0 1)
  contT : ContinuousOn T (Icc 0 1)
  capC : N (C 0) ≤ 100000
  capT : N (T 0) ≤ 100000
  source : ∀ y ∈ Ioo (0:ℝ) 1, |h*coupling k (r+h*y)| ≤ 10
  row : ∀ y ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ ε ∧
    HasDerivAt C (stepRhs k r h y (C y) + e) y
  change : ∀ y ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ ε ∧
    HasDerivAt T (stepRhs k r h y (T y) + (h*coupling k (r+h*y)) • J (C y) + e) y

end HawkingRadiation.Response.Endpoint
