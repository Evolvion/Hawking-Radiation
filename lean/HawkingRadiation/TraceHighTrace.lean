import HawkingRadiation.Wall
import Mathlib.Algebra.QuadraticDiscriminant

/-! # A determinant bound on the outgoing energy trace

The free energy in every direction is bounded by the exponential of
the integrated potential. The two singular values have product one.
Keeping this determinant in the trace estimate removes the first-order
term at high frequency.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.HighFrequency

open Transfer

variable {g : ℝ → ℝ} {k t r s : ℝ} {P Q : Solution g k (Ioi t)}

theorem trace_bound {z w : ℂ} {H : ℝ} (hH : 0 < H) (hd : wedge z w = 1)
    (h : ∀ x y, dot z x y ^ 2 + dot w x y ^ 2 ≤ H*(x^2+y^2)) :
    Complex.normSq z + Complex.normSq w ≤ H + 1/H := by
  have hh (x : ℝ) :
      0 ≤ (H-z.re^2-w.re^2)*(x*x) + (-2*(z.re*z.im+w.re*w.im))*x + (H-z.im^2-w.im^2) := by
    have hu := h x 1
    unfold dot at hu
    linarith only [hu]
  have hc := discrim_le_zero hh
  have he := congrArg (fun x : ℝ => x^2) hd
  unfold discrim at hc
  unfold wedge at he
  rw [Complex.normSq_apply,Complex.normSq_apply]
  apply le_of_mul_le_mul_left _ hH
  rw [mul_add H H,mul_one_div,div_self hH.ne']
  linarith only [hc,he]

theorem reduced_trace (ho : Outgoing P) (hg : Speed g t) (hk : 0 < k) (hr : t < r)
    (hs : tail g r / k ≤ s) :
    P.re.freeEnergy r + P.im.freeEnergy r ≤ exp s + exp (-s) := by
  have hd := (P.reduced_area r).trans (ho.area hg.start hr)
  have he := trace_bound (exp_pos s) hd (fun x y =>
    (P.reduced_mix x y r).symm.trans_le ((ho.mix_upper hg hk hr x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hs) (by positivity))))
  rw [one_div,← exp_neg] at he
  simp only [Solution.reducedField,Solution.reducedVelocity,Complex.normSq_apply] at he
  unfold Wave.freeEnergy
  linarith only [he]

private theorem shear (w : Wave g k (Ioi t)) (hg : Speed g t) (hk : 0 < k) (hr : t < r) :
    k^2*r^4*w.energy r ≤ (k*r+g r)^2*w.freeEnergy r := by
  have hp := hg.pos hr
  have hx := hg.radius_pos hr
  have he : k^2*r^4*w.energy r =
      (k*r)^2*w.Y r^2 + (k*r*w.Z r-g r*w.Y r)^2 := by
    unfold Wave.energy Wave.Y Wave.Z
    field_simp
    ring
  rw [he, Wave.freeEnergy]
  have hh := mul_nonneg (by positivity : 0 ≤ k*r*g r)
    (show 0 ≤ (w.Y r + w.Z r)^2 + w.Y r^2 + w.Z r^2 by positivity)
  linarith only [hh,sq_nonneg (g r*w.Z r)]

theorem row_upper (ho : Outgoing P) (hg : Speed g t) (hk : 0 < k) (hr : t < r)
    (hu : g r ≤ 1-t/r) (hs : tail g r / k ≤ s) :
    Complex.normSq (P.F r) + Complex.normSq (P.B r) ≤
      (k*r+(1-t/r))^2*(exp s + exp (-s)) := by
  have hp := hg.pos hr
  have hx := hg.radius_pos hr
  have he : Complex.normSq (P.F r) + Complex.normSq (P.B r) =
      k^2*r^4*P.re.energy r + k^2*r^4*P.im.energy r := by
    simp only [Solution.F,Solution.B,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_neg]
    simp only [Complex.normSq_apply,Solution.velocity,Solution.field,Wave.energy]
    ring
  rw [he]
  refine (add_le_add (shear P.re hg hk hr) (shear P.im hg hk hr)).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (reduced_trace ho hg hk hr hs) (sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hu _) 2) (by positivity)

theorem inverse_at_radius (ho : Outgoing P) (hi : Incoming Q) (hg : Speed g t)
    (ht : 0 < t) (hk : 0 < k) (hr : t < r)
    (hu : g r ≤ 1-t/r) (hs : tail g r / k ≤ s) :
    (P.D Q r)⁻¹ ≤ (k*r+(1-t/r))^2*(exp s + exp (-s)) + 2*k^2*t^2 := by
  rw [ho.inverse_spectrum hi ht hk hr]
  exact add_le_add_left (((hi.contracts ht hr).row_bound (P.F r) (P.B r)).trans
    (row_upper ho hg hk hr hu hs)) _

end HawkingRadiation.Uniform.HighFrequency
