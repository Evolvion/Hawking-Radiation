import HawkingRadiation.MatchedImpedanceCentre

/-! # Uniform replacement of the outgoing row by its static shift -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Matched

open Transfer Throat

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

def impedanceError (b : ℝ) :=
  2*((cut b)^2*diskBound (1/2)+8*(cut b)^2) + (cut b)^2*wallBound (1/2) + 4 + (cut b)^4

theorem impedanceError_nonneg (b : ℝ) : 0 ≤ impedanceError b := by
  unfold impedanceError wallBound diskBound
  positivity

theorem Row.static_denom (w : Row e t b k D N) (h : Profile e α β b δ μ)
    (hs : e.τ = 4*π*t) (hk : 0 < k) (hN : N ∈ Ioc (0:ℝ) 2)
    (hc : k*(t*cut b) ≤ 1/2) :
    |w.d-Complex.normSq (shiftedAt w.core.Q (cut b))| ≤ impedanceError b*k^2*t^2 := by
  have he : Complex.normSq (shiftedAt w.core.Q (cut b)) - Complex.normSq w.z =
      2*staticShift e b k t*(w.z.re*w.v.re+w.z.im*w.v.im) +
      (staticShift e b k t)^2*Complex.normSq w.v := by
    change Complex.normSq (w.z + (staticShift e b k t : ℂ)*w.v) - _ = _
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h₀ := (w.contracts h hs).rows.2
  have h₁ := (w.contracts h hs).cross.trans (Real.sqrt_le_one.mpr
    (sub_le_self _ (Complex.normSq_nonneg _)))
  have h₂ : |(w.M.re-staticShift e b k t)*(w.z.re*w.v.re+w.z.im*w.v.im)| ≤
      ((cut b)^2*diskBound (1/2)+8*(cut b)^2)*k^2*t^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans (w.static_error h hs hk hc)
  have h₃ := (mul_le_of_le_one_right (Complex.normSq_nonneg w.M) h₀).trans
    (w.impedance h hs hk hc)
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) (h.static_bound hs hk) 2
  rw [sq_abs] at h₄
  have h₅ := (mul_le_of_le_one_right (sq_nonneg _) h₀).trans h₄
  have h₆ := mul_le_mul_of_nonneg_left hN.2 (show 0 ≤ 2*k^2*t^2 by positivity)
  have h₇ := mul_nonneg (show 0 ≤ 2*k^2*t^2 by positivity) hN.1.le
  have hp : 0 ≤ wallBound (1/2) := by unfold wallBound; positivity
  rw [impedanceError,abs_le]
  constructor <;> linarith only [he,w.expansion h hs,h₃,h₅,h₆,h₇,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,mul_nonneg (Complex.normSq_nonneg w.M) (Complex.normSq_nonneg w.v),
    mul_nonneg (sq_nonneg (staticShift e b k t)) (Complex.normSq_nonneg w.v),
    show 0 ≤ (cut b)^2*wallBound (1/2)*k^2*t^2 by positivity,
    show 0 ≤ (cut b)^4*k^2*t^2 by positivity,sq_nonneg (k*t)]

end HawkingRadiation.Matched
