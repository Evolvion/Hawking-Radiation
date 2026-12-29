import HawkingRadiation.GaussianSegment

/-! Reconstruction of the reverse reflection from the slower forward flow.
The variable z = r/(1+l r) solves a linear terminal-value problem. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

private def tail (b : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ t in x..b, f t

private lemma tail_cont {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) : ContinuousOn (tail b f) (Icc a b) := by
  have he := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := b) (b := a) (f := f) (by rw [uIcc_comm,uIcc_of_le hab]; exact hc.integrableOn_Icc)
  rw [uIcc_comm,uIcc_of_le hab] at he
  rw [show tail b f = -(fun x => ∫ t in b..x, f t) by
    funext x; exact intervalIntegral.integral_symm b x]
  exact he.neg

private lemma tail_deriv {a b x : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (tail b f) (-f x) x := by
  have hh := hc.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_left
    ((hc.mono (Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le)
    (hh.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hh.continuousAt (isOpen_Ioo.mem_nhds hx))

namespace Segment
variable {a b : ℝ} (p : Segment a b) (hv : ContinuousOn p.v (Icc a b))

private def β (R : ℝ) := 1/R

private def C (x R : ℝ) := 2*(β R*p.ratio x R + √x*p.v R)
private def J (x R : ℝ) := exp (tail b (p.C x) R)
private def z (x R : ℝ) := tail b (fun t => β t*p.J x t) R / p.J x R
private def w (x R : ℝ) := 1-(1+p.ratio x R)*p.z x R
private def Q (x R : ℝ) := β R*(1+p.ratio x R)

include p in
private lemma β_cont : ContinuousOn β (Icc a b) :=
  continuousOn_const.div continuousOn_id (fun _ hr => (p.left.trans_le hr.1).ne')

private lemma J_pos (x R : ℝ) : 0 < p.J x R := exp_pos _

include hv in
private lemma C_cont (x : ℝ) : ContinuousOn (p.C x) (Icc a b) :=
  continuousOn_const.mul ((p.β_cont.mul (p.ratio_cont x)).add (continuousOn_const.mul hv))

include hv in
private lemma J_cont (x : ℝ) : ContinuousOn (p.J x) (Icc a b) :=
  continuous_exp.comp_continuousOn (tail_cont p.order (p.C_cont hv x))

include hv in
private lemma z_cont (x : ℝ) : ContinuousOn (p.z x) (Icc a b) :=
  (tail_cont p.order (p.β_cont.mul (p.J_cont hv x))).div
    (p.J_cont hv x) (fun _ _ => (p.J_pos _ _).ne')

private lemma z_end (x : ℝ) : p.z x b = 0 := by simp [z,tail]

private lemma z_nonneg (x : ℝ) {R : ℝ} (hr : R ∈ Icc a b) :
    0 ≤ p.z x R := by
  refine div_nonneg (intervalIntegral.integral_nonneg hr.2 ?_) (p.J_pos _ _).le
  intro t ht
  exact mul_nonneg (one_div_nonneg.mpr (p.left.trans_le (hr.1.trans ht.1)).le)
    (p.J_pos _ _).le

include hv in
private lemma z_deriv (x : ℝ) {R : ℝ} (hr : R ∈ Ioo a b) :
    HasDerivAt (p.z x) (p.C x R*p.z x R - β R) R := by
  have h₁ := tail_deriv (p.β_cont.mul (p.J_cont hv x)) hr
  have h₂ : HasDerivAt (p.J x) (p.J x R*(-p.C x R)) R :=
    (tail_deriv (p.C_cont hv x) hr).exp
  have hp := p.J_pos x R
  refine (h₁.fun_div h₂ hp.ne').congr_deriv ?_
  unfold z
  simp only [Pi.mul_def]
  field_simp
  ring

include hv in
private lemma w_pos (x : ℝ) {R : ℝ} (hr : R ∈ Icc a b) :
    0 < p.w x R := by
  let H (r : ℝ) := p.w x r*exp (tail b (p.Q x) r)
  have hc : ContinuousOn (p.Q x) (Icc a b) :=
    p.β_cont.mul (continuousOn_const.add (p.ratio_cont x))
  have hw : ContinuousOn (p.w x) (Icc a b) :=
    continuousOn_const.sub ((continuousOn_const.add (p.ratio_cont x)).mul (p.z_cont hv x))
  have hd (r : ℝ) (h : r ∈ Ioo a b) :
      HasDerivAt H (-(2*√x*p.v r*p.z x r)*exp (tail b (p.Q x) r)) r := by
    have hh := ((((p.ratio_deriv x h).const_add 1).mul (p.z_deriv hv x h)).const_sub 1)
    refine (hh.mul (tail_deriv hc h).exp).congr_deriv ?_
    simp only [Pi.mul_apply,Q,C,β]
    ring
  have hm : AntitoneOn H (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (hw.mul (continuous_exp.comp_continuousOn (tail_cont p.order hc)))
      (f' := fun r => -(2*√x*p.v r*p.z x r)*exp (tail b (p.Q x) r)) ?_ ?_
    · rw [interior_Icc]
      exact fun r h => (hd r h).hasDerivWithinAt
    · rw [interior_Icc]
      intro r h
      have := p.hv r h
      have := p.z_nonneg x (Ioo_subset_Icc_self h)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  have he := hm hr (right_mem_Icc.mpr p.order) hr.2
  have hh : H b = 1 := by simp [H,w,p.z_end,tail]
  rw [hh] at he
  exact pos_of_mul_pos_left (zero_lt_one.trans_le he) (exp_pos _).le

private def reverseRatio (x R : ℝ) := p.z x R/(1-p.ratio x R*p.z x R)

include hv in
private lemma reverse_denom (x : ℝ) {R : ℝ} (hr : R ∈ Icc a b) :
    p.z x R < 1-p.ratio x R*p.z x R := by
  have he := p.w_pos hv x hr
  unfold w at he
  linarith

include hv in
private lemma reverse_deriv (x : ℝ) {R : ℝ} (hr : R ∈ Ioo a b) :
    HasDerivAt (p.reverseRatio x)
      (-(1/R)*(1-p.reverseRatio x R^2)+2*√x*p.v R*p.reverseRatio x R) R := by
  have hz := p.z_deriv hv x hr
  have h := Ioo_subset_Icc_self hr
  have hn := (p.z_nonneg x h).trans_lt (p.reverse_denom hv x h)
  refine (hz.fun_div (((p.ratio_deriv x hr).mul hz).const_sub 1) hn.ne').congr_deriv ?_
  unfold reverseRatio
  simp only [C,β,Pi.mul_apply]
  have hR := p.left.trans hr.1
  field_simp
  ring

private lemma flip_mem {R : ℝ} (hr : R ∈ Icc (-b) (-a)) : -R ∈ Icc a b := by
  constructor <;> linarith [hr.1,hr.2]

private lemma flip_mem' {R : ℝ} (hr : R ∈ Ioo (-b) (-a)) : -R ∈ Ioo a b := by
  constructor <;> linarith [hr.1,hr.2]

/-- A reverse solution constructed from the forward flow, requiring no
existence hypothesis on a second radial system. -/
def reverse (h : ContinuousOn p.v (Icc a b)) : Inward (-b) (-a) where
  β R := 1/(-R)
  v R := p.v (-R)
  l x R := p.reverseRatio x (-R)
  rates R hr := ⟨one_div_nonneg.mpr (p.left.trans (flip_mem' hr).1).le,p.hv _ (flip_mem' hr)⟩
  start x _ := by simp [reverseRatio,p.z_end]
  cont x _ := by
    have hc : ContinuousOn (p.reverseRatio x) (Icc a b) :=
      (p.z_cont h x).div (continuousOn_const.sub ((p.ratio_cont x).mul (p.z_cont h x)))
        (fun _ hr => ((p.z_nonneg x hr).trans_lt (p.reverse_denom h x hr)).ne')
    exact hc.comp continuousOn_id.neg (fun _ hr => flip_mem hr)
  range x _ _ hr := by
    have hz := p.z_nonneg x (flip_mem hr)
    have hl := p.reverse_denom h x (flip_mem hr)
    exact ⟨div_nonneg hz (hz.trans hl.le),(div_lt_one (hz.trans_lt hl)).mpr hl⟩
  flow x _ R hr := by
    refine ((p.reverse_deriv h x (flip_mem' hr)).comp R (hasDerivAt_id' R).neg).congr_deriv ?_
    ring

/-- The finite-lead Gaussian ordering from the optical speed comparison
alone, with a continuous slower density. -/
theorem gaussian_order (q : Segment a b) (hq : ContinuousOn q.v (Icc a b))
    (h : ∀ R ∈ Ioo a b, p.v R ≤ q.v R) {s : ℝ} (hs : 0 < s) :
    cost s (probability q.A) ≤ cost s (probability p.A) := by
  refine p.forward.gaussian_order q.forward (q.reverse hq) p.bounded q.bounded p.order ?_ hs
  intro R hr
  simp only [forward,reverse,neg_neg,true_and,and_true]
  exact h R hr

end Segment
end HawkingRadiation.Uniform
