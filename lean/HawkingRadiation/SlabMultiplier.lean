import HawkingRadiation.Heat

/-! # Removing one exponential waiting time from the Euler product

The Planck factor after division by the first resolvent is still an
order-preserving multiplier. Its elementary pointwise lower bound is
sufficient to detect a strict gain at small positive heat times.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

private def coeff (a : ℝ) (j : ℕ) : ℝ := (a/π)^2 / (j+1:ℝ)^2

private def partialProd (a k : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + coeff a j * k^2)


variable {a k : ℝ}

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

private theorem planck_eq (k : ℝ) :
    planck k = (1 / hsinc (1/2) k) * exp (-((1/2)*k)) := by
  have he : exp k - 1 = 2*sinh ((1/2)*k) * exp ((1/2)*k) := by
    rw [sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_mul,
      ← exp_add, ← exp_add, neg_add_cancel, exp_zero]
    ring_nf
  rw [planck,he,hsinc,exp_neg,one_div (sinh _ / _),inv_div]
  ring

def c₀ : ℝ := ((1/2)/π)^2

theorem c₀_pos : 0 < c₀ := by unfold c₀; positivity

def remainder (k : ℝ) := (1+c₀*k^2)*planck k

theorem remainder_multiplier : Multiplier remainder := by
  have hm (n : ℕ) : Multiplier (fun k => (1+c₀*k^2) / partialProd (1/2) k (n+1)) := by
    have hu := Multiplier.prod
      (fun j => Multiplier.resolvent (coeff_nonneg (1/2) (j+1))) n
    have he (k : ℝ) : (1+c₀*k^2) / partialProd (1/2) k (n+1) =
        ∏ j ∈ Finset.range n, 1/(1+coeff (1/2) (j+1)*k^2) := by
      have hh := c₀_pos
      rw [partialProd,Finset.prod_range_succ',Finset.prod_div_distrib,Finset.prod_const_one,
        show coeff (1/2) 0 = c₀ by simp [coeff,c₀],mul_comm _ (1+c₀*k^2)]
      simpa only [mul_one] using mul_div_mul_left (1:ℝ)
        (∏ j ∈ Finset.range n, (1+coeff (1/2) (j+1)*k^2)) (by positivity : 1+c₀*k^2 ≠ 0)
    simp_rw [he]
    exact hu
  have hlim : Multiplier (fun k => (1+c₀*k^2)/hsinc (1/2) k) := by
    apply Multiplier.limit hm
    intro k hk
    have ht := (partial_tendsto (a := 1/2) (by norm_num) hk).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div ht (hsinc_pos (by norm_num) hk).ne'
  have he (k : ℝ) : remainder k = (1+c₀*k^2)/hsinc (1/2) k * exp (-((1/2)*k)) := by
    rw [remainder,planck_eq]; ring
  rw [funext he]
  exact hlim.mul (Multiplier.exponential (by norm_num))

theorem remainder_lower (hk : 0 < k) : exp (-k) ≤ remainder k := by
  have he := Spectrum.exp_sub_one_pos hk
  have h₀ : exp (-k) ≤ planck k := by
    rw [planck,le_div_iff₀ he,mul_sub,← exp_add,neg_add_cancel,exp_zero,mul_one]
    linarith only [add_one_le_exp (-k)]
  exact h₀.trans (le_mul_of_one_le_left ((exp_pos _).le.trans h₀)
    (le_add_of_nonneg_right (mul_nonneg c₀_pos.le (sq_nonneg _))))

theorem remainder_continuous : ContinuousOn remainder (Ioi 0) := by
  intro k hk
  have he := Spectrum.exp_sub_one_pos (show 0 < k from hk)
  unfold remainder planck
  fun_prop (disch := exact he.ne')

end HawkingRadiation.Heat.Slab
