import HawkingRadiation.AngularGreenFlow

/-!
# The outgoing angular Green function on a segment

For both free leads we use the physical flux variable, not its quotient
by the frequency. Multiplication by the conjugate frequency makes the
interior angular energy contribute with the dissipative sign.
-/
noncomputable section
namespace HawkingRadiation.Angular.Green
open Set Filter Complex
open scoped Topology ComplexConjugate

def J (k : ℂ) (X : Pair) (r : ℝ) := (conj k * conj (X.u r) * X.p r).im
def Z (e : Exterior) (Λ a b r : ℝ) (k : ℂ) :=
  let X := leftWave e Λ a k
  let Y := rightWave e Λ a b k
  I*k*X.u r*Y.u r/W X Y r

variable {e : Exterior} {Λ a b r s σ : ℝ} {k : ℂ} {X Y : Pair}

lemma ODE.cJ (hx : ODE e Λ a b k X) : ContinuousOn (J k X) (Icc a b) :=
  continuous_im.comp_continuousOn
    ((continuousOn_const.mul (conjCLE.continuous.comp_continuousOn hx.cu)).mul hx.cp)

lemma ODE.dJ (hx : ODE e Λ a b k X) (hr : r ∈ Ioo a b) :
    HasDerivAt (J k X)
      (-(k.im*(c e r*‖X.p r‖^2+(d e Λ r+‖k‖^2*m e r)*‖X.u r‖^2))) r := by
  have hd := (((conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    (hx.du r hr)).const_mul (conj k)).mul (hx.dp r hr))
  refine (imCLM.hasFDerivAt.comp_hasDerivAt r hd).congr_deriv ?_
  simp only [← normSq_eq_norm_sq,normSq_apply]
  simp only [imCLM_apply,ContinuousLinearEquiv.coe_coe,conjCLE_apply,Function.comp_apply,
    add_im,mul_re,mul_im,ofReal_re,ofReal_im,
    conj_re,conj_im,sub_re,sub_im,pow_two]
  ring

lemma ODE.anti (hx : ODE e Λ a b k X) (h : Segment e Λ a b) (hk : 0 ≤ k.im) :
    AntitoneOn (J k X) (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hx.cJ
  · rw [interior_Icc]
    exact fun _ hr => (hx.dJ hr).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hx.dJ ht).deriv]
    have hg := (e.speed_bounds (h.left.trans ht.1)).1
    have ha := e.A_pos (h.left.trans ht.1).le
    have hh := h.pos
    unfold c m d
    exact neg_nonpos.mpr (by positivity)

lemma ODE.current (hx : ODE e Λ a b k X) (hk : k.im = 0)
    (hr : r ∈ Icc a b) : J k X r = J k X a := by
  have hd (s : ℝ) (hs : s ∈ Ioo a r) : HasDerivAt (J k X) 0 s := by
    simpa [hk] using hx.dJ (r := s) ⟨hs.1,hs.2.trans_le hr.2⟩
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := J k X)
    hr.1 (hx.cJ.mono (Icc_subset_Icc_right hr.2)) hd intervalIntegrable_const
  simpa [sub_eq_zero] using he.symm

private lemma nsq {u : ℝ → ℂ} {z : ℂ} (h : HasDerivAt u z r) :
    HasDerivAt (fun t => ‖u t‖^2) (2*((u r).re*z.re+(u r).im*z.im)) r := by
  have hr : HasDerivAt (fun t => (u t).re) z.re r := reCLM.hasFDerivAt.comp_hasDerivAt r h
  have hi : HasDerivAt (fun t => (u t).im) z.im r := imCLM.hasFDerivAt.comp_hasDerivAt r h
  simp_rw [← normSq_eq_norm_sq,normSq_apply]
  refine ((hr.mul hr).add (hi.mul hi)).congr_deriv ?_
  ring

lemma ODE.static (hx : ODE e Λ a b (I*σ) X) (h : Segment e Λ a b) (hs : 0 < σ) :
    AntitoneOn (fun t => J (I*σ) X t - σ^2*t^2*‖X.u t‖^2) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => J (I*σ) X t - σ^2*t^2*‖X.u t‖^2)
      (-(σ*c e t*‖X.p t+σ*(t:ℂ)^2*X.u t‖^2 +
        (σ*d e Λ t+2*σ^2*t)*‖X.u t‖^2)) t := by
    have ht' := zero_lt_one.trans (h.left.trans ht.1)
    have hg := (e.speed_bounds (h.left.trans ht.1)).1
    refine ((hx.dJ ht).sub ((((hasDerivAt_id' t).fun_pow 2).const_mul (σ^2)).mul
      (nsq (hx.du t ht)))).congr_deriv ?_
    simp only [← normSq_eq_norm_sq,normSq_apply]
    simp only [mul_re,mul_im,ofReal_re,ofReal_im,
      I_re,I_im,add_re,add_im,Nat.cast_ofNat,Nat.reduceSub,c,m,pow_two]
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (hx.cJ.sub ((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hx.cu.norm.pow 2)))
  · rw [interior_Icc]
    exact fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    apply (hd _ ht).deriv.trans_le
    have ht' := zero_lt_one.trans (h.left.trans ht.1)
    have hg := (e.speed_bounds (h.left.trans ht.1)).1
    have ha := e.A_pos (h.left.trans ht.1).le
    have hh := h.pos
    unfold c d
    exact neg_nonpos.mpr (by positivity)

namespace Segment
variable (h : Segment e Λ a b)
include h

lemma startJ (k : ℂ) : J k (leftWave e Λ a k) a = -(‖k‖^2*a^2) := by
  have he := h.anchor k (left_mem_Icc.mpr h.order) (-(a^2))
  rw [J,he.1,he.2,← normSq_eq_norm_sq]
  simp [mul_im,normSq_apply,-ofReal_pow]
  ring

lemma endJ (k : ℂ) : J k (rightWave e Λ a b k) b = ‖k‖^2*b^2 := by
  have he := h.anchor k (right_mem_Icc.mpr h.order) (b^2)
  rw [J,he.1,he.2,← normSq_eq_norm_sq]
  simp [mul_im,normSq_apply,-ofReal_pow]
  ring

lemma leftJ (hk : 0 ≤ k.im) (hn : k ≠ 0) (hr : r ∈ Icc a b) :
    J k (leftWave e Λ a k) r < 0 := by
  have hh := (h.waveODE k a (-(a^2))).anti h hk (left_mem_Icc.mpr h.order) hr hr.1
  rw [h.startJ] at hh
  have := zero_lt_one.trans h.left
  exact hh.trans_lt (neg_neg_of_pos (by positivity))

lemma rightJ (hk : 0 ≤ k.im) (hn : k ≠ 0) (hr : r ∈ Icc a b) :
    0 < J k (rightWave e Λ a b k) r := by
  have hh := (h.waveODE k b (b^2)).anti h hk hr (right_mem_Icc.mpr h.order) hr.2
  rw [h.endJ] at hh
  have := zero_lt_one.trans (h.left.trans_le h.order)
  exact lt_of_lt_of_le (by positivity) hh

lemma imagJ (hs : 0 < σ) (hr : r ∈ Icc a b) :
    ‖I*σ‖^2 * ‖(rightWave e Λ a b (I*σ)).u r‖^2 ≤
      J (I*σ) (rightWave e Λ a b (I*σ)) r := by
  have hh := (h.waveODE _ b (b^2)).static h hs hr (right_mem_Icc.mpr h.order) hr.2
  dsimp only at hh
  rw [h.endJ,(h.anchor _ (right_mem_Icc.mpr h.order) (b^2)).1,norm_one,norm_mul,
    norm_I,norm_real,Real.norm_eq_abs,abs_of_pos hs,one_mul,one_pow,mul_one,sub_self] at hh
  rw [norm_mul,norm_I,norm_real,Real.norm_eq_abs,abs_of_pos hs,one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _)
    (one_le_pow₀ (h.left.le.trans hr.1))) (sq_nonneg _)) (sub_nonneg.mp hh)


omit h in
lemma real_num (k : ℂ) (X Y : Pair) (r : ℝ) :
    (I*k*X.u r*Y.u r * conj (W X Y r)).re =
    ‖X.u r‖^2 * J k Y r - ‖Y.u r‖^2 * J k X r := by
  simp only [W,J,← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,
    mul_re,mul_im,I_re,I_im,conj_re,conj_im]
  ring

lemma numerator (hk : 0 ≤ k.im) (hn : k ≠ 0) (hr : r ∈ Icc a b) :
    0 < (I*k*(leftWave e Λ a k).u r*(rightWave e Λ a b k).u r *
      conj (W (leftWave e Λ a k) (rightWave e Λ a b k) r)).re := by
  have hh := h.leftJ hk hn hr
  have ht : (leftWave e Λ a k).u r ≠ 0 := by
    intro he
    simp [J,he] at hh
  rw [real_num]
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hh.le).trans_lt
    (mul_pos (by positivity) (h.rightJ hk hn hr)))

lemma denom (hk : 0 ≤ k.im) (hn : k ≠ 0) (hr : r ∈ Icc a b) :
    W (leftWave e Λ a k) (rightWave e Λ a b k) r ≠ 0 := by
  intro he
  have hh := h.numerator hk hn hr
  simp [he] at hh

omit h in
lemma real_Z (e : Exterior) (Λ a b r : ℝ) (k : ℂ) : (Z e Λ a b r k).re =
    (‖(leftWave e Λ a k).u r‖^2 * J k (rightWave e Λ a b k) r -
      ‖(rightWave e Λ a b k).u r‖^2 * J k (leftWave e Λ a k) r) /
      ‖W (leftWave e Λ a k) (rightWave e Λ a b k) r‖^2 := by
  rw [← real_num]
  simp only [Z,div_re,← normSq_eq_norm_sq]
  simp only [mul_re,conj_re,conj_im]
  ring

lemma re_nonneg (hk : 0 ≤ k.im) (hn : k ≠ 0) (hr : r ∈ Icc a b) :
    0 ≤ (Z e Λ a b r k).re := by
  rw [real_Z,← real_num]
  exact div_nonneg (h.numerator hk hn hr).le (sq_nonneg _)

lemma imag_le (hs : 0 < σ) (hr : r ∈ Icc a b) : ‖Z e Λ a b r (I*σ)‖ ≤ 1 := by
  have hk : 0 ≤ (I*σ).im := by simpa using hs.le
  have hn : I*σ ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hs.ne')
  suffices hh : ‖Z e Λ a b r (I*σ)‖^2 ≤ (Z e Λ a b r (I*σ)).re by
    nlinarith [hh.trans (re_le_norm _)]
  rw [real_Z]
  simp only [Z,norm_div,norm_mul,norm_I,one_mul,div_pow,mul_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_left (h.imagJ hs hr) (sq_nonneg ‖(leftWave e Λ a (I*σ)).u r‖)
  rw [norm_mul,norm_I,one_mul] at he
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖(rightWave e Λ a b (I*σ)).u r‖)
    (h.leftJ hk hn hr).le]

lemma analyticZ (hk : 0 ≤ k.im) (hn : k ≠ 0) (hr : r ∈ Icc a b) :
    AnalyticAt ℂ (Z e Λ a b r) k := by
  have hx := h.wave_entire (left_mem_Icc.mpr h.order) (-(a^2)) hr
  have hy := h.wave_entire (right_mem_Icc.mpr h.order) (b^2) hr
  have hi : Differentiable ℂ (fun k : ℂ => I*k) := by fun_prop
  exact (((hi.mul hx.1).mul hy.1).analyticAt k).div
    (((hx.1.mul hy.2).sub (hx.2.mul hy.1)).analyticAt k) (h.denom hk hn hr)

lemma mirrorZ (k : ℂ) (hr : r ∈ Icc a b) :
    Z e Λ a b r (-conj k) = conj (Z e Λ a b r k) := by
  obtain ⟨hl,hl'⟩ := h.mirror k (left_mem_Icc.mpr h.order) (-(a^2)) hr
  obtain ⟨hg,hg'⟩ := h.mirror k (right_mem_Icc.mpr h.order) (b^2) hr
  simp [Z,W,leftWave,rightWave,hl,hl',hg,hg']

end Segment
end HawkingRadiation.Angular.Green
