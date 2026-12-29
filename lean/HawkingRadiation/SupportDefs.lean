import Mathlib.Basic.Real.Basic

/-! # The polynomials for the sharp mass--lapse bound

We work in horizon units. The first argument of `N` and `D` is the radial
variable `x`, the second the auxiliary charge parameter `c`.
-/
noncomputable section

namespace HawkingRadiation.Support

def N (x c : ℝ) : ℝ := 2*x - 3 + 4*c/x

def D (x c : ℝ) : ℝ := 4*x^2 - (5 + 4*c)*x + 12*c - 8*c^2/x

def Nx (x c : ℝ) : ℝ := 2 - 4*c/x^2

def Dx (x c : ℝ) : ℝ := 8*x - (5 + 4*c) + 8*c^2/x^2

/-- The numerator of the derivative of `(N - l) / D`. -/
def R (l x c : ℝ) : ℝ :=
  -8*x^2 + (3+l)*(8*x-5) + c*(-36-4*l+40/x) + 8*(l-3)*c^2/x^2

end HawkingRadiation.Support
