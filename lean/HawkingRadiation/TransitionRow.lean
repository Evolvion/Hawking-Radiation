import HawkingRadiation.Wall
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Outgoing row bounds for a variation of the optical speed

The determinant removes the leading quadratic growth of the trace.
The square-root bound on the cancelling combination is sufficient
when the optical speed perturbation has an inverse-radius tail.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response
open Transfer

variable {g : ℝ → ℝ} {k t r : ℝ} {P : Solution g k (Ioi t)}

private theorem exponential (x : ℝ) (hx : 1 ≤ x) :
    exp (3/x) ≤ 27 ∧ x*(exp (3/x)-1) ≤ 81 := by
  have hp : 0 < x := by linarith
  have hu : exp (3/x) ≤ 27 := by
    refine (exp_le_exp.mpr (show 3/x ≤ 3 by rw [div_le_iff₀ hp]; linarith)).trans ?_
    rw [show (3:ℝ) = 1+1+1 by norm_num,exp_add,exp_add,← pow_two,← pow_succ]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 3).trans (by norm_num)
  refine ⟨hu,?_⟩
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(3/x))) (exp_pos (3/x)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  field_simp at h'
  linarith

private theorem component (w : Wave g k (Ioi t)) (hg : Speed g t) (hk : 0 < k)
    (hr : t < r) (ha : 1 ≤ k*r) :
    k^2*r^4*w.energy r ≤ ((k*r)^2 + k*r + 1)*w.freeEnergy r := by
  have hp := hg.pos hr
  have hu := hg.le hr
  have hw : (g r*w.Y r)^2 ≤ w.Y r^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have he : k^2*r^4*w.energy r =
      (k*r)^2*w.Y r^2 + (k*r*w.Z r-g r*w.Y r)^2 := by
    unfold Wave.energy Wave.Y Wave.Z
    field_simp
    ring
  rw [he, Wave.freeEnergy]
  have hx := mul_le_mul_of_nonneg_left
    (sq_nonneg (w.Z r + g r*w.Y r)) (show 0 ≤ k*r by linarith)
  have hy := mul_le_mul_of_nonneg_left hw (show 0 ≤ k*r by linarith)
  nlinarith only [hw,hx,hy,sq_nonneg (w.Z r)]

private theorem row_sq (P : Solution g k (Ioi t)) (r : ℝ) :
    ‖P.F r‖^2 + ‖P.B r‖^2 =
      k^2*(r^4*P.re.energy r + r^4*P.im.energy r) := by
  simp only [← Complex.normSq_eq_norm_sq,Solution.F,Solution.B,Complex.normSq_mul,
    Complex.normSq_ofReal,Complex.normSq_neg]
  simp only [Complex.normSq_apply,Solution.velocity,
    Solution.field,Wave.energy]
  ring

private theorem trace (hg : Speed g t) (ho : Outgoing P) (hk : 0 < k) (hr : t < r)
    (ha : 1 ≤ k*r) :
    ‖P.F r‖^2 + ‖P.B r‖^2 ≤ 2*(k*r)^2+270*(k*r) := by
  have hp := hg.radius_pos hr
  have ht : tail g r / k ≤ 3/(k*r) := by
    refine (div_le_div_of_nonneg_right (hg.tail_bound hr) hk.le).trans ?_
    field_simp
    exact le_rfl
  have he : P.re.freeEnergy r ≤ exp (3/(k*r)) := by
    have hh := ho.mix_upper hg hk hr 1 0
    simpa [Solution.mix,Wave.freeEnergy,Wave.Y,Wave.Z,Wave.combine] using
      hh.trans (show exp (tail g r / k) * (1^2+0^2) ≤ exp (3/(k*r)) by
        simpa using exp_le_exp.mpr ht)
  have hi : P.im.freeEnergy r ≤ exp (3/(k*r)) := by
    have hh := ho.mix_upper hg hk hr 0 1
    simpa [Solution.mix,Wave.freeEnergy,Wave.Y,Wave.Z,Wave.combine] using
      hh.trans (show exp (tail g r / k) * (0^2+1^2) ≤ exp (3/(k*r)) by
        simpa using exp_le_exp.mpr ht)
  rw [row_sq,mul_add,← mul_assoc,← mul_assoc]
  refine (add_le_add (component P.re hg hk hr ha) (component P.im hg hk hr ha)).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add he hi) (by positivity)).trans ?_
  obtain ⟨h₁,h₂⟩ := exponential _ ha
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_pos hk hp).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_pos hk hp).le
  nlinarith only [h₁,h₃,h₄,ha]

theorem row_small (hg : Speed g t) (ho : Outgoing P) (hk : 0 < k) (hr : t < r)
    (ha : k*r ≤ 1) : ‖P.F r‖ + ‖P.B r‖ ≤ 100 := by
  let b := 1/k
  have hb : r ≤ b := (le_div_iff₀ hk).mpr (by linarith)
  have hc := hr.trans_le hb
  have hkb : k*b = 1 := by unfold b; field_simp
  have hd := trace hg ho hk hc hkb.ge
  rw [hkb] at hd
  have hm : ‖P.F r‖^2 + ‖P.B r‖^2 ≤ ‖P.F b‖^2 + ‖P.B b‖^2 := by
    rw [row_sq,row_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (P.re.inward_contraction (convex_Ioi t) (Ioi_subset_Ioi hg.start) hr hc hb)
      (P.im.inward_contraction (convex_Ioi t) (Ioi_subset_Ioi hg.start) hr hc hb))
      (sq_nonneg _)
  nlinarith only [hm,hd,sq_nonneg (‖P.F r‖-‖P.B r‖)]

theorem row_large (hg : Speed g t) (ho : Outgoing P) (hk : 0 < k) (hr : t < r)
    (ha : 1 ≤ k*r) :
    ‖P.F r‖ + ‖P.B r‖ ≤ 100*(k*r) ∧ ‖P.F r + Complex.I * P.B r‖ ≤ 100 * Real.sqrt (k*r) := by
  have hd := trace hg ho hk hr ha
  have hp := mul_pos hk (hg.radius_pos hr)
  constructor
  · have hh := mul_le_mul_of_nonneg_right ha hp.le
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hd,hh,sq_nonneg (‖P.F r‖-‖P.B r‖),sq_nonneg (k*r)]
  · have hcancel (x y : ℂ) : ‖x + Complex.I*y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*wedge x y := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,wedge]
      ring
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [hcancel,ho.row_det hg.start hr,mul_pow (100:ℝ),Real.sq_sqrt hp.le]
    linarith

end HawkingRadiation.Response
