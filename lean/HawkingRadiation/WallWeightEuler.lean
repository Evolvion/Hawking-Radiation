import HawkingRadiation.WallWeightPotential

/-! # Removing the first Euler factor from the hyperbolic product -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

private def coeff (a : ℝ) (j : ℕ) : ℝ := (a/π)^2 / (j+1:ℝ)^2

private def partialProd (a k : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + coeff a j * k^2)

variable {a k α : ℝ}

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


theorem shifted_hsinc :
    Multiplier (fun k => (1+k^2/(4*π^2))/hsinc (1/2) k) := by
  let c := coeff (1/2)
  have he (k : ℝ) : 1+k^2/(4*π^2)=1+c 0*k^2 := by unfold c coeff; norm_num; ring
  have hm (n : ℕ) :
      Multiplier (fun k => (1+k^2/(4*π^2))/partialProd (1/2) k (n+1)) := by
    have hh := Multiplier.prod (fun j => Multiplier.resolvent
      (coeff_nonneg (1/2) (j+1))) n
    convert hh using 1
    funext y
    have hp : 0 < 1+c 0*y^2 := by
      have := coeff_nonneg (1/2) 0
      unfold c
      positivity
    rw [partialProd,Finset.prod_range_succ',Finset.prod_div_distrib,
      Finset.prod_const_one,he,mul_comm _ (1+coeff _ 0*y^2)]
    simpa only [mul_one] using mul_div_mul_left 1 (∏ j ∈ Finset.range n, (1+c (j+1)*y^2)) hp.ne'
  apply Multiplier.limit hm
  intro k hk
  exact tendsto_const_nhds.div
    ((partial_tendsto (by norm_num : (0:ℝ) < 1/2) hk).comp (tendsto_add_atTop_nat 1))
    (hsinc_pos (by norm_num) hk).ne'

private theorem planck_eq (k : ℝ) :
    planck k = (1 / hsinc (1/2) k) * exp (-((1/2)*k)) := by
  have he : exp k - 1 = 2*sinh ((1/2)*k) * exp ((1/2)*k) := by
    rw [sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_mul,
      ← exp_add, ← exp_add, neg_add_cancel, exp_zero]
    ring_nf
  rw [planck,he,hsinc,exp_neg,one_div (sinh _ / _),inv_div]
  ring


theorem modified_planck (ha : 0 ≤ α) (hu : α ≤ 0.005) :
    Multiplier (fun k => planck k/factor α (k^2)) := by
  rcases ha.eq_or_lt with rfl|ha'
  · simpa [factor] using Multiplier.planck
  have hh := shifted_hsinc.mul (bounded_multiplier ha' hu)
  apply Multiplier.limit (fun _ => hh)
  intro k hk
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  have hp := factor_pos ha (sq_nonneg k)
  rw [potential,sqrt_sq hk.le,neg_add,neg_add,exp_add,exp_add,exp_neg (log _),exp_neg (log _),
    exp_log (by positivity : 0 < 1+k^2/(4*π^2)),exp_log hp,planck_eq,
    show 1/2*k = k/2 by ring]
  field_simp

end HawkingRadiation.Uniform.ColdWall
