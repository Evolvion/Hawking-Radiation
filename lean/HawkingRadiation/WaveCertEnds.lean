import HawkingRadiation.WaveCertPhase

/-! # Residual conditions at the two normalized ends -/

open Filter Set Real
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

/-- In the inner coordinate v = n(r-1), set β=w/τ. The coefficient below
is w/(n g), split into the pole and a continuous part. -/
def coreRate (β n a τ v : ℝ) : ℝ :=
  β/v + β*((2*τ-a+τ*v/n)/(τ*n+a*v))

def coreRhs (ρ β n v : ℝ) (u : Vec) : Vec :=
  ρ • J u + (-2/(n+v)) • D u + (Complex.I*(β/v:ℝ)) • u

/-- Differential residual of the incoming column after removal of its
singular common phase. -/
structure CoreTrial (β n a τ : ℝ) (V : ℝ → Vec) (ε : ℝ) : Prop where
  start : V 0 = free (-1)
  cont : ContinuousOn V (Icc 0 1)
  residual : ∀ v ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ ε ∧
    HasDerivAt V (coreRhs (coreRate β n a τ v) β n v (V v) + e) v

/-- At the Schwarzschild endpoint the pole-free source is w/n times
the rotated incoming column. -/
structure CoreTangent (w n : ℝ) (V U : ℝ → Vec) (ε : ℝ) : Prop where
  start : U 0 = 0
  cont : ContinuousOn U (Icc 0 1)
  residual : ∀ v ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ ε ∧
    HasDerivAt U (coreRhs (w/v+w/n) w n v (U v) + (w/n) • J (V v) + e) v

/-- For v=R/r the charged tail has α=μ/R, γ=ν/R² and Z=wR. -/
def farF (α γ v : ℝ) : ℝ := 1-α*v+γ*v^2
def farG (α γ v : ℝ) : ℝ := -α+2*γ*v
def farChange (a b v : ℝ) : ℝ := -a*v+b*v^2

/-- The nonoscillating part of the residual of the Laurent polynomial. -/
def farL (f g v : ℝ) (m : ℝ → ℂ) : ℂ :=
  ((2*v*f+v^2*g:ℝ):ℂ)*deriv m v + ((v^2*f:ℝ):ℂ)*deriv (deriv m) v +
    ((v*g:ℝ):ℂ)*m v

def farRes (Z α γ v : ℝ) (m : ℝ → ℂ) : ℂ :=
  2*Complex.I*Z*deriv m v - farL (farF α γ v) (farG α γ v) v m

/-- Outgoing reduced column in the dephased coordinates. -/
def farTrialState (Z α γ v : ℝ) (m : ℝ → ℂ) : Vec :=
  (m v, Complex.I*m v - ((v^2*farF α γ v/Z:ℝ):ℂ)*deriv m v)

def farTrialChange (Z α γ a b v : ℝ) (m u : ℝ → ℂ) : Vec :=
  (u v, Complex.I*u v - ((v^2/Z:ℝ):ℂ)*
    ((farF α γ v:ℂ)*deriv u v + (farChange a b v:ℂ)*deriv m v))

/-- The row values actually used as data at r=R. -/
def farRow (Z α γ : ℝ) (m : ℝ → ℂ) : Vec :=
  ((farF α γ 1:ℂ)*(m 1 + deriv m 1) - Complex.I*Z*m 1, Z*m 1)

def farRowChange (Z α γ a b : ℝ) (m u : ℝ → ℂ) : Vec :=
  ((farF α γ 1:ℂ)*(u 1 + deriv u 1) + (farChange a b 1:ℂ)*(m 1 + deriv m 1) -
    Complex.I*Z*u 1, Z*u 1)

structure FarTrial (Z α γ : ℝ) (m : ℝ → ℂ) (ε : ℝ) : Prop where
  start : m 0 = 1
  diff : Differentiable ℝ m
  diff' : Differentiable ℝ (deriv m)
  residual : ∀ v ∈ Ioo (0:ℝ) 1, ‖farRes Z α γ v m‖ ≤ ε

/-- a and b are the derivatives of α and γ. -/
structure FarTangent (Z α γ a b : ℝ) (m u : ℝ → ℂ) (ε : ℝ) : Prop where
  start : u 0 = 0
  diff : Differentiable ℝ u
  diff' : Differentiable ℝ (deriv u)
  residual : ∀ v ∈ Ioo (0:ℝ) 1,
    ‖farRes Z α γ v u - farL (farChange a b v) (farG a b v) v m‖ ≤ ε

end HawkingRadiation.WaveCert
