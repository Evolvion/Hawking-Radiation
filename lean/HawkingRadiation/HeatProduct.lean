import HawkingRadiation.HeatOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-! # Euler products and the Planck multiplier

The imaginary-axis Euler product produces the reciprocal of sinh(x)/x
and the quotient of two such products. Translating the two arguments
to infinity with a fixed separation gives the exponential multiplier.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

private def coeff (a : ℝ) (j : ℕ) : ℝ := (a/π)^2 / (j+1:ℝ)^2

private def partialProd (a k : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + coeff a j * k^2)

def hsinc (a k : ℝ) : ℝ := sinh (a*k) / (a*k)

variable {a b k : ℝ}

theorem hsinc_pos (ha : 0 < a) (hk : 0 < k) : 0 < hsinc a k :=
  div_pos (sinh_pos_iff.mpr (mul_pos ha hk)) (mul_pos ha hk)

private theorem partial_tendsto (ha : 0 < a) (hk : 0 < k) :
    Tendsto (partialProd a k) atTop (𝓝 (hsinc a k)) := by
  let z : ℂ := ↑(a*k/π) * Complex.I
  have he : (π:ℂ) * z = ↑(a*k) * Complex.I := by
    unfold z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ pi_ne_zero]
  have hp (n : ℕ) :
      (∏ j ∈ Finset.range n, ((1:ℂ) - z^2 / (j+1:ℂ)^2)) = ↑(partialProd a k n) := by
    rw [partialProd, Complex.ofReal_prod]
    refine Finset.prod_congr rfl ?_
    intro j _
    unfold z coeff
    push_cast
    rw [mul_pow _ Complex.I, Complex.I_sq]
    ring
  have h := (Complex.continuous_im.tendsto _).comp (Complex.tendsto_euler_sin_prod z)
  have he' (n : ℕ) :
      ((π:ℂ) * z * ∏ j ∈ Finset.range n, ((1:ℂ) - z^2 / (j+1:ℂ)^2)).im =
        (a*k) * partialProd a k n := by
    rw [he,hp,mul_right_comm,Complex.mul_I_im,← Complex.ofReal_mul,Complex.ofReal_re]
  simp only [Function.comp_def,he'] at h
  simp only [he,Complex.sin_mul_I,Complex.mul_I_im,
    ← Complex.ofReal_sinh,Complex.ofReal_re] at h
  have hu := h.div_const (a*k)
  have hx := (mul_pos ha hk).ne'
  simp only [mul_div_cancel_left₀ _ hx] at hu
  exact hu

private theorem coeff_nonneg (a : ℝ) (j : ℕ) : 0 ≤ coeff a j := by
  unfold coeff
  positivity

private theorem coeff_mono (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : coeff a j ≤ coeff b j :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg ha pi_pos.le) (div_le_div_of_nonneg_right hab pi_pos.le) 2) (sq_nonneg _)

theorem Multiplier.inv_hsinc (ha : 0 < a) :
    Multiplier (fun k => 1 / hsinc a k) := by
  have hm (n : ℕ) : Multiplier (fun k => 1 / partialProd a k n) := by
    simpa only [Finset.prod_div_distrib, Finset.prod_const_one,partialProd] using
      Multiplier.prod (fun j => Multiplier.resolvent (coeff_nonneg a j)) n
  apply Multiplier.limit hm
  intro k hk
  exact tendsto_const_nhds.div (partial_tendsto ha hk) (hsinc_pos ha hk).ne'

theorem Multiplier.hsinc_ratio (ha : 0 < a) (hab : a ≤ b) :
    Multiplier (fun k => hsinc a k / hsinc b k) := by
  have hm (n : ℕ) : Multiplier (fun k => partialProd a k n / partialProd b k n) := by
    simpa only [Finset.prod_div_distrib,partialProd] using
      Multiplier.prod (fun j => Multiplier.ratio (coeff_nonneg a j) (coeff_mono ha.le hab j)) n
  apply Multiplier.limit hm
  intro k hk
  have hb := ha.trans_le hab
  exact (partial_tendsto ha hk).div (partial_tendsto hb hk) (hsinc_pos hb hk).ne'

private theorem translate (ha : 0 < a) (hk : 0 < k) :
    hsinc a k / hsinc (a+b) k =
      (1+b/a) * ((1-exp (-(a*(2*k)))) /
        (exp (b*k)-exp (-(b*k))*exp (-(a*(2*k))))) := by
  have he (x : ℝ) : sinh ((a+x)*k) * (2*exp (-(a*k))) =
      exp (x*k)-exp (-(x*k))*exp (-(a*(2*k))) := by
    rw [sinh_eq, show ∀ y : ℝ, y / 2 * (2 * exp (-(a*k))) = y * exp (-(a*k)) by
      intro y; ring, sub_mul, ← exp_add, ← exp_add, ← exp_add]
    ring_nf
  have he₀ := he 0
  simp only [add_zero,zero_mul,exp_zero,neg_zero,one_mul] at he₀
  rw [← he₀,← he b, mul_div_mul_right _ _ (by positivity)]
  unfold hsinc
  rw [div_div_div_comm, mul_div_mul_right _ _ hk.ne',
    div_eq_mul_inv _ (a/(a+b)), inv_div, add_div, div_self ha.ne',mul_comm]

/-- The extra exponential is obtained by translating the arguments of
the hyperbolic products, keeping a fixed positive gap. -/
theorem Multiplier.exponential (hb : 0 ≤ b) :
    Multiplier (fun k => exp (-(b*k))) := by
  let a := fun n : ℕ => (n:ℝ)+1
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hm (n : ℕ) := Multiplier.hsinc_ratio (ha n) (le_add_of_nonneg_right hb)
  apply Multiplier.limit hm
  intro k hk
  have ht : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n => exp (-(a n*(2*k)))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.atTop_mul_const (by positivity)))
  have hv := ((tendsto_const_nhds (x := b)).div_atTop ht).const_add 1
  have hw := (hu.const_sub 1).div ((hu.const_mul (exp (-(b*k)))).const_sub (exp (b*k)))
    (by simp)
  simp_rw [translate (ha _) hk]
  simpa only [add_zero,sub_zero,mul_zero,one_mul,one_div,exp_neg,Pi.div_def] using hv.mul hw

/-- The bounded part of the normalized Planck density after k². -/
def planck (k : ℝ) := k / (exp k - 1)

private theorem planck_eq (k : ℝ) :
    planck k = (1 / hsinc (1/2) k) * exp (-((1/2)*k)) := by
  have he : exp k - 1 = 2*sinh ((1/2)*k) * exp ((1/2)*k) := by
    rw [sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_mul,
      ← exp_add, ← exp_add, neg_add_cancel, exp_zero]
    ring_nf
  rw [planck,he,hsinc,exp_neg,one_div (sinh _ / _),inv_div]
  ring

theorem Multiplier.planck : Multiplier planck := by
  rw [funext planck_eq]
  exact (Multiplier.inv_hsinc (by norm_num)).mul (Multiplier.exponential (by norm_num))

end HawkingRadiation.Heat
