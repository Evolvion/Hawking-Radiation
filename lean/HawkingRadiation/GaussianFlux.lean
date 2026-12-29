import HawkingRadiation.HotEstimate

/-! Conservation and the logarithmic amplitude bound on a finite radial
segment, for any frequency in the closed upper half-plane. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Complex Set
open scoped ComplexConjugate

structure LeadFlow (B X : ℝ) (k : ℂ) where
  left : 0 < B
  order : B ≤ X
  v : ℝ → ℝ
  hv : ∀ R ∈ Ioo B X, 0 ≤ v R
  a : ℝ → ℂ
  b : ℝ → ℂ
  ca : ContinuousOn a (Icc B X)
  cb : ContinuousOn b (Icc B X)
  a₀ : a B = 1
  b₀ : b B = 0
  da : ∀ R ∈ Ioo B X, HasDerivAt a (b R/R) R
  db : ∀ R ∈ Ioo B X, HasDerivAt b (a R/R+2*I*k*v R*b R) R

private lemma deriv_sq_norm {a : ℝ → ℂ} {a' : ℂ} {R : ℝ} (hd : HasDerivAt a a' R) :
    HasDerivAt (fun x => ‖a x‖^2) (2*((a R).re*a'.re+(a R).im*a'.im)) R := by
  have hr : HasDerivAt (fun x => (a x).re) a'.re R :=
    reCLM.hasFDerivAt.comp_hasDerivAt R hd
  have hi : HasDerivAt (fun x => (a x).im) a'.im R :=
    imCLM.hasFDerivAt.comp_hasDerivAt R hd
  simp_rw [← normSq_eq_norm_sq, normSq_apply]
  refine ((hr.mul hr).add (hi.mul hi)).congr_deriv ?_
  ring

namespace LeadFlow
variable {B X : ℝ} {k : ℂ} (h : LeadFlow B X k)

/-- The flux is conserved on the real axis and increasing in the upper half-plane. -/
lemma flux_deriv (R : ℝ) (hr : R ∈ Ioo B X) :
    HasDerivAt (fun x => ‖h.a x‖^2-‖h.b x‖^2) (4*k.im*h.v R*‖h.b R‖^2) R := by
  refine ((deriv_sq_norm (h.da R hr)).sub (deriv_sq_norm (h.db R hr))).congr_deriv ?_
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im,
    div_ofReal_re, div_ofReal_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, re_ofNat, im_ofNat]
  ring

lemma flux (hk : 0 ≤ k.im) (R : ℝ) (hr : R ∈ Icc B X) :
    1 ≤ ‖h.a R‖^2 - ‖h.b R‖^2 := by
  have hm : MonotoneOn (fun x => ‖h.a x‖^2-‖h.b x‖^2) (Icc B X) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((h.ca.norm.pow 2).sub (h.cb.norm.pow 2))
    · rw [interior_Icc]
      exact fun x hx => (h.flux_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      erw [(h.flux_deriv x hx).deriv]
      have := h.hv x hx
      positivity
  simpa [h.a₀, h.b₀] using hm (left_mem_Icc.mpr h.order) hr hr.1

lemma ratio (hk : 0 ≤ k.im) (R : ℝ) (hr : R ∈ Icc B X) :
    ‖h.b R/h.a R‖ < 1 := by
  have hl : ‖h.b R‖ < ‖h.a R‖ := by
    nlinarith [h.flux hk R hr, norm_nonneg (h.b R), norm_nonneg (h.a R)]
  rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt hl)]
  exact hl

lemma lower (hk : 0 ≤ k.im) (R : ℝ) (hr : R ∈ Icc B X) : 1 ≤ ‖h.a R‖ := by
  nlinarith [h.flux hk R hr, norm_nonneg (h.a R), sq_nonneg ‖h.b R‖]

lemma upper (hk : 0 ≤ k.im) (R : ℝ) (hr : R ∈ Icc B X) : ‖h.a R‖ ≤ R/B := by
  have hp (x : ℝ) (hx : x ∈ Icc B X) : 0 < x := h.left.trans_le hx.1
  have ha : AntitoneOn (fun x => ‖h.a x‖^2/x^2) (Icc B X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((h.ca.norm.pow 2).div (continuousOn_id.pow 2) (fun x hx => (pow_pos (hp x hx) 2).ne'))
    · rw [interior_Icc]
      intro x hx
      exact (((h.da x hx).norm_sq).fun_div ((hasDerivAt_id' x).fun_pow 2)
        (pow_pos (hp x (Ioo_subset_Icc_self hx)) 2).ne').differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx' := hp x (Ioo_subset_Icc_self hx)
      have hd := ((h.da x hx).norm_sq).fun_div ((hasDerivAt_id' x).fun_pow 2)
        (pow_pos hx' 2).ne'
      erw [hd.deriv]
      have hba : ‖h.b x‖ ≤ ‖h.a x‖ := by
        nlinarith [h.flux hk x (Ioo_subset_Icc_self hx), norm_nonneg (h.b x), norm_nonneg (h.a x)]
      have hc := norm_inner_le_norm (𝕜 := ℝ) (h.a x) (h.b x / x)
      rw [Real.norm_eq_abs, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx'] at hc
      have he := (le_abs_self _).trans (hc.trans
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hba hx'.le) (norm_nonneg _)))
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      field_simp at he
      nlinarith [mul_le_mul_of_nonneg_right he hx'.le]
  have hb := ha (left_mem_Icc.mpr h.order) hr hr.1
  have hl := h.left
  have hR := hp R hr
  simp only [h.a₀,norm_one,one_pow] at hb
  field_simp at hb ⊢
  nlinarith [norm_nonneg (h.a R)]

/-- Homogeneous differences cannot grow faster than the radius. The dissipation
term is allowed to be arbitrarily large, with no uniform bound on the speed density. -/
private lemma difference {a b : ℝ → ℂ} (hk : 0 ≤ k.im)
    (ca : ContinuousOn a (Icc B X)) (cb : ContinuousOn b (Icc B X))
    (ha : a B = 0) (hb : b B = 0)
    (da : ∀ R ∈ Ioo B X, HasDerivAt a (b R/R) R)
    (db : ∀ R ∈ Ioo B X, HasDerivAt b (a R/R+2*I*k*h.v R*b R) R) :
    a X = 0 := by
  let E (R : ℝ) := ‖a R‖^2+‖b R‖^2
  have hp (x : ℝ) (hx : x ∈ Icc B X) : 0 < x := h.left.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ Ioo B X) :
      HasDerivAt E (2*(E x-‖a x-b x‖^2)/x - 4*k.im*h.v x*‖b x‖^2) x := by
    refine ((deriv_sq_norm (da x hx)).add (deriv_sq_norm (db x hx))).congr_deriv ?_
    unfold E
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, sub_re, sub_im,
      div_ofReal_re, div_ofReal_im, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im, re_ofNat, im_ofNat]
    ring
  have he (x : ℝ) (hx : x ∈ Ioo B X) :
      HasDerivAt (fun y => E y/y^2)
      (-(2*‖a x-b x‖^2/x + 4*k.im*h.v x*‖b x‖^2)/x^2) x := by
    have hxp := hp x (Ioo_subset_Icc_self hx)
    refine ((hd x hx).fun_div ((hasDerivAt_id' x).fun_pow 2)
      (pow_pos hxp 2).ne').congr_deriv ?_
    norm_num
    field_simp
    ring
  have hanti : AntitoneOn (fun x => E x/x^2) (Icc B X) := by
    have hc : ContinuousOn E (Icc B X) := (ca.norm.pow 2).add (cb.norm.pow 2)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hc.div (continuousOn_id.pow 2) (fun x hx => (pow_pos (hp x hx) 2).ne'))
    · rw [interior_Icc]
      exact fun x hx => (he x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      erw [(he x hx).deriv]
      have := h.hv x hx
      have := hp x (Ioo_subset_Icc_self hx)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have he' := hanti (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order
  have hX := hp X (right_mem_Icc.mpr h.order)
  simp [E, ha, hb] at he'
  have hu : ‖a X‖^2 + ‖b X‖^2 ≤ 0 := by
    simpa using (div_le_iff₀ (pow_pos hX 2)).mp he'
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖b X‖, norm_nonneg (a X)])

/-- Symmetry of the terminal amplitude follows from the flow, with the
same real optical density at reflected frequencies. -/
theorem reflection (hk : 0 ≤ k.im) (p : LeadFlow B X (-conj k)) (hv : p.v = h.v) :
    p.a X = conj (h.a X) := by
  let a (x : ℝ) := p.a x - conj (h.a x)
  let b (x : ℝ) := p.b x - conj (h.b x)
  have hc : Continuous (conj : ℂ → ℂ) := conjCLE.continuous
  have ca : ContinuousOn a (Icc B X) := p.ca.sub (hc.comp_continuousOn h.ca)
  have cb : ContinuousOn b (Icc B X) := p.cb.sub (hc.comp_continuousOn h.cb)
  have hconj {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hd : HasDerivAt f f' x) :
      HasDerivAt (fun y => conj (f y)) (conj f') x :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd
  apply sub_eq_zero.mp
  refine p.difference (a := a) (b := b) (by simpa) ca cb (by simp [a,p.a₀,h.a₀])
    (by simp [b,p.b₀,h.b₀]) ?_ ?_
  · intro R hr
    refine ((p.da R hr).sub (hconj (h.da R hr))).congr_deriv ?_
    simp [b,sub_div]
  · intro R hr
    refine ((p.db R hr).sub (hconj (h.db R hr))).congr_deriv ?_
    simp [a,b,hv,sub_div,map_ofNat]
    ring

end LeadFlow
end HawkingRadiation.Uniform
