import HawkingRadiation.TransitionCross
import HawkingRadiation.FreedomCoreQuad

/-! # Finite smooth lapse layers with saturated tangential pressure

With H = r f and B = r² Q the two unknowns are recovered by quadrature.
The map on B is a contraction for the layers considered here. The upper
source bound permits a growing charge at the inner layer and a decreasing
one at the outer layer. -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.FiniteLayer

structure Data where
  A : ℝ → ℝ
  lo : ℝ
  R : ℝ
  a : ℝ
  q : ℝ
  M : ℝ
  smooth : ContDiff ℝ ∞ A
  mono : Monotone A
  left : ∀ r : ℝ, r ≤ lo → A r = a
  right : ∀ r : ℝ, R ≤ r → A r = 1
  lo_gt : 1 < lo
  ordered : lo < R
  apos : 0 < a
  qpos : 0 < q
  Mn : 0 ≤ M
  small : 5*R*(R-1)*(1-a)/a^3 < 1
  lower : 0 < a*q - 5*R*(R-1)/a^2*(1-a)
  upper : a*q + M*(1-a) < (99/100)*a
  cap : ∀ s ∈ Icc lo R, ∀ h : ℝ, 0 ≤ h → a^2*(s-2) ≤ h → s^2-5*s*h ≤ M

namespace Data
variable (p : Data) {r : ℝ}

def temp := p.a * (1-p.q)
def H (B : ℝ → ℝ) (r : ℝ) :=
  (∫ x in (1:ℝ)..r, p.A x ^ 2 * (1-B x/x^2)) / p.A r ^ 2
def update (B : ℝ → ℝ) (r : ℝ) :=
  (p.a*p.q + ∫ x in (1:ℝ)..r, (x^2-5*x*p.H B x)*deriv p.A x) / p.A r

structure Solves (B : ℝ → ℝ) : Prop where
  cont : Continuous B
  fixed : ∀ r : ℝ, 0 < r → B r = p.update B r
  bounds : ∀ r : ℝ, 1 ≤ r → B r ∈ Icc (0:ℝ) (99/100)

theorem R_gt : 1 < p.R := p.lo_gt.trans p.ordered
theorem R_pos : 0 < p.R := zero_lt_one.trans p.R_gt
theorem a_le : p.a ≤ 1 := by
  rw [← p.left p.lo le_rfl,← p.right p.R le_rfl]
  exact p.mono p.ordered.le

theorem A_range (r : ℝ) : p.A r ∈ Icc p.a 1 := by
  constructor
  · rcases le_total r p.lo with h|h
    · exact (p.left r h).ge
    rw [← p.left p.lo le_rfl]
    exact p.mono h
  rcases le_total r p.R with h|h
  · rw [← p.right p.R le_rfl]
    exact p.mono h
  exact (p.right r h).le

theorem A_pos (r : ℝ) : 0 < p.A r := p.apos.trans_le (p.A_range r).1
theorem A_one : p.A 1 = p.a := p.left _ p.lo_gt.le
theorem dA (r : ℝ) : HasDerivAt p.A (deriv p.A r) r :=
  (p.smooth.differentiable (by simp) r).hasDerivAt
theorem dA_nonneg (r : ℝ) : 0 ≤ deriv p.A r := p.mono.deriv_nonneg
theorem deriv_smooth : ContDiff ℝ ∞ (deriv p.A) := (contDiff_infty_iff_deriv.mp p.smooth).2

theorem dA_left (hr : r < p.lo) : deriv p.A r = 0 := by
  have he : p.A =ᶠ[𝓝 r] fun _ => p.a := by
    filter_upwards [gt_mem_nhds hr] with x hx using p.left x (le_of_lt hx)
  rw [he.deriv_eq,deriv_const']

theorem dA_right (hr : p.R < r) : deriv p.A r = 0 := by
  have he : p.A =ᶠ[𝓝 r] fun _ => (1:ℝ) := by
    filter_upwards [lt_mem_nhds hr] with x hx using p.right x (le_of_lt hx)
  rw [he.deriv_eq,deriv_const']

theorem q_lt : p.q < 99/100 := by
  apply lt_of_mul_lt_mul_left _ p.apos.le
  linarith only [p.upper,mul_nonneg p.Mn (sub_nonneg.mpr p.a_le)]

end Data
end HawkingRadiation.FiniteLayer
