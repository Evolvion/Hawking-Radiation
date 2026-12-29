import HawkingRadiation.ImpedanceFlux

/-! A bounded positive-real function for each observation radius.
Exponentiation reduces its Poisson formula to the lead-amplitude theorem. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Complex
open scoped Topology ComplexConjugate

def Z (v : ℝ → ℝ) (a b r : ℝ) (k : ℂ) :=
  I * (L v a k).u r * (R v a b k).u r / (R v a b k).p a

def density (v : ℝ → ℝ) (a b r : ℝ) (k : ℝ) := (Z v a b r k).re

variable {a b r : ℝ} {v : ℝ → ℝ} {k : ℂ}

namespace Segment

variable (h : Segment a b v)

include h

theorem denom (hk : 0 ≤ k.im) : (R v a b k).p a ≠ 0 := by
  intro he
  have hh := h.rflux hk (left_mem_Icc.mpr h.order)
  simp [J,he] at hh

theorem wr (k : ℂ) (hr : r ∈ Icc a b) :
    W (L v a k) (R v a b k) r = (R v a b k).p a := by
  rw [(h.basisODE 1 0 k).wronskian (h.rightODE k) hr]
  simp [W]

theorem real_Z (k : ℂ) (hr : r ∈ Icc a b) :
    (Z v a b r k).re = (‖(L v a k).u r‖^2 * J (R v a b k) r -
      ‖(R v a b k).u r‖^2 * J (L v a k) r) / ‖(R v a b k).p a‖^2 := by
  rw [Z,← h.wr k hr,div_re,← normSq_eq_norm_sq]
  simp only [W,J,← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,
    mul_re,mul_im,I_re,I_im,conj_re,conj_im]
  ring

theorem re_nonneg (hk : 0 ≤ k.im) (hr : r ∈ Icc a b) : 0 ≤ (Z v a b r k).re := by
  rw [h.real_Z k hr]
  exact div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (h.lflux hk hr)).trans (mul_nonneg (sq_nonneg _) (h.rflux hk hr).le))) (sq_nonneg _)

theorem re_upper (hk : 0 ≤ k.im) (hr : r ∈ Icc a b) :
    (Z v a b r k).re * J (R v a b k) r ≤ ‖(R v a b k).u r‖^2 := by
  rcases (h.re_nonneg hk hr).eq_or_lt with he|hp
  · rw [← he,zero_mul]
    exact sq_nonneg _
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (re_le_norm _) 2)
    (h.rflux hk hr).le).trans ?_
  rw [h.real_Z k hr,Z,norm_div,norm_mul,norm_mul,norm_I,one_mul,div_pow,mul_pow]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have he := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖(R v a b k).u r‖)
    (h.lflux hk hr)
  linarith only [mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg ‖(R v a b k).u r‖)]

theorem analyticZ (hk : 0 ≤ k.im) (hr : r ∈ Icc a b) : AnalyticAt ℂ (Z v a b r) k := by
  have hb := right_mem_Icc.mpr h.order
  have hl := h.entire 1 0 hr
  have hb₁ := h.entire 1 0 hb
  have hb₂ := h.entire 0 1 hb
  have ha := left_mem_Icc.mpr h.order
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      Differentiable ℂ (fun k => (R v a b k).u x) ∧
      Differentiable ℂ (fun k => (R v a b k).p x) := by
    have hc := hb₂.2.sub (differentiable_const (I*b^2) |>.mul hb₂.1)
    have he := (differentiable_const (I*b^2) |>.mul hb₁.1).sub hb₁.2
    exact ⟨(hc.mul (h.entire 1 0 hx).1).add (he.mul (h.entire 0 1 hx).1),
      (hc.mul (h.entire 1 0 hx).2).add (he.mul (h.entire 0 1 hx).2)⟩
  exact ((differentiable_const I |>.mul hl.1 |>.mul (hd r hr).1).analyticAt k).div
    ((hd a ha).2.analyticAt k) (h.denom hk)

theorem mirrorZ (k : ℂ) (hr : r ∈ Icc a b) :
    Z v a b r (-conj k) = conj (Z v a b r k) := by
  rw [Z,Z,(h.mirrorL k hr).1,(h.mirrorR k hr).1,
    (h.mirrorR k (left_mem_Icc.mpr h.order)).2]
  simp [div_neg,neg_div]

theorem bounded (hr : r ∈ Icc a b) :
    BoundedAmplitude (fun k => Complex.exp (Z v a b r k)) where
  analytic k hk := (h.analyticZ hk hr).cexp
  lower k hk := by rw [norm_exp]; exact Real.one_le_exp_iff.mpr (h.re_nonneg hk hr)
  upper := by
    refine ⟨Real.exp (2*b^2/r^4),fun k hk => ?_⟩
    rw [norm_exp,Real.exp_le_exp,le_div_iff₀ (pow_pos (h.left.trans_le hr.1) _)]
    apply le_of_mul_le_mul_right _ (h.rflux hk hr)
    rw [mul_comm _ (r^4),mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.re_upper hk hr) (by positivity)).trans
      (h.rflux_bound hk hr)
  even x := by
    have he := h.mirrorZ x hr
    rw [Complex.conj_ofReal] at he
    rw [Complex.ofReal_neg,he,norm_exp,norm_exp,conj_re]

theorem poisson (hr : r ∈ Icc a b) {σ : ℝ} (hs : 0 < σ) :
    IntegrableOn (fun k => density v a b r k / (k^2+σ^2)) (Ioi 0) ∧
    (∫ k in Ioi 0, density v a b r k / (k^2+σ^2)) = π/(2*σ)*(Z v a b r (I*σ)).re := by
  let G (k : ℝ) := 1/‖Complex.exp (Z v a b r k)‖^2
  obtain ⟨hi,he⟩ := (h.bounded hr).poisson hs (G := G) (fun _ _ => rfl)
  have hn : (fun k => density v a b r k / (k^2+σ^2)) =
      (fun k => (1/(2*σ^2))*poissonLoss σ G k) := by
    funext k
    simp only [G,poissonLoss,density]
    rw [one_div (‖_‖^2),Real.log_inv,neg_neg,Real.log_pow,norm_exp,Real.log_exp]
    push_cast
    rw [add_comm (σ^2)]
    field_simp
  rw [hn,integral_const_mul,he,norm_exp,Real.log_exp]
  exact ⟨hi.const_mul _,by field_simp⟩

end Segment
end HawkingRadiation.Uniform.Weyl
