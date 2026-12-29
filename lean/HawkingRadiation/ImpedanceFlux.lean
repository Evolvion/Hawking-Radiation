import HawkingRadiation.ImpedanceFlow

/-! Dissipation at complex frequency. Dividing the positive energy by
the current yields a bound uniform in the entire closed upper half-plane. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Complex
open scoped Topology ComplexConjugate

def J (X : Pair) (r : ℝ) := (conj (X.u r) * X.p r).im
def S (X : Pair) (r : ℝ) := ‖X.p r‖^2 + r^4*‖X.u r‖^2

variable {a b r : ℝ} {v : ℝ → ℝ} {X : Pair} {k : ℂ}

private lemma nsq {u : ℝ → ℂ} {d : ℂ} (h : HasDerivAt u d r) :
    HasDerivAt (fun t => ‖u t‖^2) (2*((u r).re*d.re+(u r).im*d.im)) r := by
  have hr : HasDerivAt (fun t => (u t).re) d.re r := reCLM.hasFDerivAt.comp_hasDerivAt r h
  have hi : HasDerivAt (fun t => (u t).im) d.im r := imCLM.hasFDerivAt.comp_hasDerivAt r h
  simp_rw [← normSq_eq_norm_sq,normSq_apply]
  refine ((hr.mul hr).add (hi.mul hi)).congr_deriv ?_
  ring

lemma ODE.cJ (hx : ODE v a b k X) : ContinuousOn (J X) (Icc a b) :=
  continuous_im.comp_continuousOn ((conjCLE.continuous.comp_continuousOn hx.cu).mul hx.cp)

lemma ODE.dJ (hx : ODE v a b k X) (hr : r ∈ Ioo a b) (hp : 0 < r) :
    HasDerivAt (J X) (-(k.im*v r/r^2*S X r)) r := by
  have hd := ((conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    (hx.du r hr)).mul (hx.dp r hr))
  refine (imCLM.hasFDerivAt.comp_hasDerivAt r hd).congr_deriv ?_
  simp only [S,imCLM_apply,ContinuousLinearEquiv.coe_coe,conjCLE_apply,Function.comp_apply,
    ← normSq_eq_norm_sq,normSq_apply,add_im,neg_im,mul_re,mul_im,ofReal_re,ofReal_im,
    neg_re,conj_re,conj_im]
  field_simp
  ring

lemma ODE.dS (hx : ODE v a b k X) (hr : r ∈ Ioo a b) (hp : 0 < r) :
    HasDerivAt (S X) (4*r^3*‖X.u r‖^2-4*k.im*v r*r^2*J X r) r := by
  refine ((nsq (hx.dp r hr)).add (((hasDerivAt_id' r).fun_pow 4).mul
    (nsq (hx.du r hr)))).congr_deriv ?_
  simp only [J,← normSq_eq_norm_sq,normSq_apply,neg_im,mul_re,mul_im,ofReal_re,ofReal_im,
    neg_re,conj_re,conj_im,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

lemma ODE.anti (hx : ODE v a b k X) (h : Segment a b v) (hk : 0 ≤ k.im) :
    AntitoneOn (J X) (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hx.cJ
  · rw [interior_Icc]
    exact fun _ hr => (hx.dJ hr (h.left.trans hr.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hx.dJ ht (h.left.trans ht.1)).deriv]
    have := h.speed t ht
    unfold S
    exact neg_nonpos.mpr (by positivity)

lemma ODE.real_current (hx : ODE v a b k X) (h : Segment a b v) (hk : k.im = 0)
    (hr : r ∈ Icc a b) : J X r = J X a := by
  have hd (s : ℝ) (hs : s ∈ Ioo a r) : HasDerivAt (J X) 0 s := by
    simpa [hk] using hx.dJ (r := s) ⟨hs.1,hs.2.trans_le hr.2⟩ (h.left.trans hs.1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := J X)
    hr.1 (hx.cJ.mono (Icc_subset_Icc_right hr.2)) hd intervalIntegrable_const
  simpa [sub_eq_zero] using he.symm

lemma Segment.lflux (h : Segment a b v) (hk : 0 ≤ k.im) (hr : r ∈ Icc a b) :
    J (L v a k) r ≤ 0 := by
  simpa [J] using (h.basisODE 1 0 k).anti h hk (left_mem_Icc.mpr h.order) hr hr.1

lemma Segment.end_current (h : Segment a b v) (k : ℂ) : J (R v a b k) b = b^2 := by
  rw [J,(h.terminal k).1,(h.terminal k).2]
  simp [mul_im,sq]

lemma Segment.rflux (h : Segment a b v) (hk : 0 ≤ k.im) (hr : r ∈ Icc a b) :
    0 < J (R v a b k) r := by
  have he := (h.rightODE k).anti h hk hr (right_mem_Icc.mpr h.order) hr.2
  rw [h.end_current] at he
  exact (pow_pos (h.left.trans_le h.order) _).trans_le he

lemma Segment.rflux_bound (h : Segment a b v) (hk : 0 ≤ k.im) (hr : r ∈ Icc a b) :
    r^4 * ‖(R v a b k).u r‖^2 ≤ 2*b^2*J (R v a b k) r := by
  let Y := R v a b k
  have hy : ODE v a b k Y := h.rightODE k
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (fun t => S Y t/J Y t)
      ((4*s^3*‖Y.u s‖^2*J Y s + k.im*v s/s^2*((S Y s)^2-(2*s^2*J Y s)^2))/(J Y s)^2) s := by
    have hp := h.left.trans hs.1
    refine ((hy.dS hs hp).fun_div (hy.dJ hs hp) (h.rflux hk (Ioo_subset_Icc_self hs)).ne').congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn (fun s => S Y s/J Y s) (Icc a b) := by
    have hc : ContinuousOn (S Y) (Icc a b) :=
      (hy.cp.norm.pow 2).add ((continuousOn_id.pow 4).mul (hy.cu.norm.pow 2))
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hc.div hy.cJ fun _ hs => (h.rflux hk hs).ne')
    · rw [interior_Icc]
      exact fun _ hs => (hd _ hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      erw [(hd s hs).deriv]
      have hp := h.left.trans hs.1
      have hj : 0 < J Y s := h.rflux hk (Ioo_subset_Icc_self hs)
      have hv := h.speed s hs
      have ht : J Y s ≤ ‖Y.u s‖ * ‖Y.p s‖ := by
        simpa only [J,norm_mul,norm_conj] using im_le_norm (conj (Y.u s) * Y.p s)
      have he : 2*s^2*J Y s ≤ S Y s := by
        unfold S
        linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg s),
          sq_nonneg (‖Y.p s‖-s^2*‖Y.u s‖)]
      have := sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) he 2)
      positivity
  have ht := hm hr (right_mem_Icc.mpr h.order) hr.2
  have hb := h.left.trans_le h.order
  have he : S Y b / J Y b = 2*b^2 := by
    unfold Y S
    rw [(h.terminal k).1,(h.terminal k).2,h.end_current]
    simp only [norm_mul,norm_I,one_mul,norm_pow,norm_real,Real.norm_of_nonneg hb.le,norm_one]
    field_simp
    ring
  change S Y r / J Y r ≤ S Y b / J Y b at ht
  have hj : 0 < J Y r := h.rflux hk hr
  rw [he, div_le_iff₀ hj] at ht
  exact le_trans (le_add_of_nonneg_left (sq_nonneg ‖Y.p r‖)) ht

end HawkingRadiation.Uniform.Weyl
