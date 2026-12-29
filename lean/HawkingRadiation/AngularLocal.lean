import HawkingRadiation.AngularRadial

/-! # Finite angular transfer with continuous frequency dependence

The Picard contraction takes values in a pair of continuous-function
spaces on a compact frequency interval. Evaluation gives all real
frequencies in that interval at once. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

open HawkingRadiation.Uniform

variable {e : Exterior} {a b Λ w : ℝ} {S : Set ℝ}

structure Local (e : Exterior) (Λ w : ℝ) (S : Set ℝ) where
  u : ℝ → ℝ
  q : ℝ → ℝ
  du : ∀ r ∈ S, HasDerivAt u (q r/(r^2*e.g r)) r
  dq : ∀ r ∈ S, HasDerivAt q ((e.A r*Λ-w^2*r^2/e.g r)*u r) r

namespace Local

def W (X Y : Local e Λ w S) (r : ℝ) := X.u r*Y.q r-X.q r*Y.u r

theorem dW (X Y : Local e Λ w S) (r : ℝ) (hr : r ∈ S) : HasDerivAt (X.W Y) 0 r := by
  refine (((X.du r hr).mul (Y.dq r hr)).sub
    ((X.dq r hr).mul (Y.du r hr))).congr_deriv ?_
  ring

def restrict (X : Local e Λ w S) {T : Set ℝ} (h : T ⊆ S) : Local e Λ w T :=
  ⟨X.u,X.q,fun _ hr => X.du _ (h hr),fun _ hr => X.dq _ (h hr)⟩

def mix (X Y : Local e Λ w S) (c d : ℝ) : Local e Λ w S where
  u r := c*X.u r+d*Y.u r
  q r := c*X.q r+d*Y.q r
  du r hr := (((X.du r hr).const_mul c).add ((Y.du r hr).const_mul d)).congr_deriv (by ring)
  dq r hr := (((X.dq r hr).const_mul c).add ((Y.dq r hr).const_mul d)).congr_deriv (by ring)

end Local

section Family

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem finite_family (e : Exterior) (Λ : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (k : C(K,ℝ)) (u v : ℝ) :
    ∃ f : ∀ t : K, Local e Λ (k t) (Ioo a b),
      (∀ t, (f t).u a = u ∧ (f t).q a = v ∧
        ContinuousOn (f t).u (Icc a b) ∧ ContinuousOn (f t).q (Icc a b)) ∧
      ∀ r, Continuous (fun t => (f t).u r) ∧ Continuous (fun t => (f t).q r) := by
  let E := C(K,ℝ)
  let c (r : ℝ) := (1/(r^2*e.g r)) • (1 : E)
  let d (r : ℝ) := (e.A r*Λ) • (1 : E) - (r^2/e.g r) • (k^2)
  have hc : ContinuousOn e.g (Icc a b) :=
    fun r hr => (e.dg (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hp (r : ℝ) (hr : r ∈ Icc a b) := (e.speed_bounds (ha.trans_le hr.1)).1
  have hrp (r : ℝ) (hr : r ∈ Icc a b) := zero_lt_one.trans (ha.trans_le hr.1)
  have hc₁ : ContinuousOn c (Icc a b) :=
    (continuousOn_const.div ((continuousOn_id.pow 2).mul hc)
      (fun r hr => (mul_pos (pow_pos (hrp r hr) 2) (hp r hr)).ne')).smul continuousOn_const
  have hc₂ : ContinuousOn d (Icc a b) :=
    (((e.cA.mono fun _ hr => (ha.trans_le hr.1).le).mul_const Λ).smul continuousOn_const).sub
      (((continuousOn_id.pow 2).div hc (fun r hr => (hp r hr).ne')).smul continuousOn_const)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let L := max 1 (max C D)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let F (r : ℝ) (z : E × E) := (c r*z.2,d r*z.1)
  have hcf (y : ℝ → E × E) (h : ContinuousOn y (Icc a b)) :
      ContinuousOn (fun r => F r (y r)) (Icc a b) :=
    (hc₁.mul h.snd).prodMk (hc₂.mul h.fst)
  have hl (r : ℝ) (hr : r ∈ Icc a b) (y z : E × E) :
      ‖F r y-F r z‖ ≤ L*‖y-z‖ := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖c r*y.2-c r*z.2‖ ≤ _
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul ((hC r hr).trans ((le_max_left _ D).trans (le_max_right _ _)))
        (norm_snd_le (y-z)) (norm_nonneg _) hL.le
    · change ‖d r*y.1-d r*z.1‖ ≤ _
      rw [← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul ((hD r hr).trans ((le_max_right C _).trans (le_max_right _ _)))
        (norm_fst_le (y-z)) (norm_nonneg _) hL.le
  obtain ⟨y,hy,cy,dy⟩ := finite_ivp hab hL
    (ContinuousMap.const K u,ContinuousMap.const K v) F hcf hl
  let ev (t : K) := ContinuousMap.evalCLM ℝ (M := ℝ) t
  have hu (t : K) (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun s => ev t (y s).1) (ev t (y r).2/(r^2*e.g r)) r := by
    refine ((ev t).hasFDerivAt.comp_hasDerivAt r
      ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r (dy r hr))).congr_deriv ?_
    change 1/(r^2*e.g r)*1*ev t (y r).2 = _
    ring
  have hv (t : K) (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun s => ev t (y s).2)
        ((e.A r*Λ-(k t)^2*r^2/e.g r)*ev t (y r).1) r := by
    refine ((ev t).hasFDerivAt.comp_hasDerivAt r
      ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r (dy r hr))).congr_deriv ?_
    change (e.A r*Λ*1-r^2/e.g r*(k t)^2)*ev t (y r).1 = _
    ring
  refine ⟨fun t => ⟨_,_,hu t,hv t⟩,?_,fun r => ⟨(y r).1.continuous,(y r).2.continuous⟩⟩
  intro t
  refine ⟨?_,?_,(ev t).continuous.comp_continuousOn cy.fst,
    (ev t).continuous.comp_continuousOn cy.snd⟩ <;> simp only [hy] <;> rfl

theorem anchor_family (e : Exterior) (Λ : ℝ) (ha : 1 < a) (hx : (2:ℝ) ∈ Ioo a b)
    (k : C(K,ℝ)) (u v : ℝ) :
    ∃ f : ∀ t : K, Local e Λ (k t) (Ioo a b),
      (∀ t, (f t).u 2 = u ∧ (f t).q 2 = v) ∧
      ∀ r, Continuous (fun t => (f t).u r) ∧ Continuous (fun t => (f t).q r) := by
  obtain ⟨f,hf,cf⟩ := finite_family e Λ ha (hx.1.trans hx.2).le k 1 0
  obtain ⟨g,hg,cg⟩ := finite_family e Λ ha (hx.1.trans hx.2).le k 0 1
  let c (t : K) := u*(g t).q 2 - v*(g t).u 2
  let d (t : K) := v*(f t).u 2 - u*(f t).q 2
  refine ⟨fun t => (f t).mix (g t) (c t) (d t),?_,?_⟩
  · intro t
    obtain ⟨fu,fq,cu,cq⟩ := hf t
    obtain ⟨gu,gq,du,dq⟩ := hg t
    have hc : ContinuousOn ((f t).W (g t)) (Icc a 2) :=
      ((cu.mul dq).sub (cq.mul du)).mono (Icc_subset_Icc_right hx.2.le)
    have hd (r : ℝ) (hr : r ∈ Ioo a 2) :=
      (f t).dW (g t) r ⟨hr.1,hr.2.trans hx.2⟩
    obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope ((f t).W (g t)) (fun _ => 0) hx.1 hc hd
    have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hx.1).ne')
    simp only [Local.W,fu,fq,gu,gq,one_mul,zero_mul,sub_zero] at hh
    simp only [Local.mix,c,d]
    exact ⟨by linear_combination u*hh,by linear_combination v*hh⟩
  · intro r
    have hc : Continuous c := (continuous_const.mul (cg 2).2).sub (continuous_const.mul (cg 2).1)
    have hd : Continuous d := (continuous_const.mul (cf 2).1).sub (continuous_const.mul (cf 2).2)
    exact ⟨(hc.mul (cf r).1).add (hd.mul (cg r).1),
      (hc.mul (cf r).2).add (hd.mul (cg r).2)⟩

end Family

theorem Local.unique (X Y : Local e Λ w S) (hc : Convex ℝ S)
    (h₂ : (2:ℝ) ∈ S) {r : ℝ} (hr : r ∈ S) (hu : X.u 2 = Y.u 2) (hq : X.q 2 = Y.q 2)
    (ha : 1 < a) (hx : (2:ℝ) ∈ Ioo a b) (hS : S ⊆ Ioo a b) :
    X.u r = Y.u r ∧ X.q r = Y.q r := by
  let k := ContinuousMap.const Unit w
  obtain ⟨f,hf,_⟩ := anchor_family e Λ ha hx k 1 0
  obtain ⟨g,hg,_⟩ := anchor_family e Λ ha hx k 0 1
  let U : Local e Λ w S := (f ()).restrict hS
  let V : Local e Λ w S := (g ()).restrict hS
  have he (A B : Local e Λ w S) : A.W B r = A.W B 2 :=
    Transfer.constant_of_deriv hc (A.dW B) hr h₂
  have h₀ : U.W V r = 1 := by
    have hu' : U.u 2 = 1 ∧ U.q 2 = 0 := hf ()
    have hv' : V.u 2 = 0 ∧ V.q 2 = 1 := hg ()
    rw [he,Local.W,hu'.1,hu'.2,hv'.1,hv'.2]
    norm_num
  have h₁ (Z : Local e Λ w S) : X.W Z r = Y.W Z r := by
    rw [he,he Y,Local.W,Local.W,hu,hq]
  have hl := h₁ U
  have hm := h₁ V
  unfold Local.W at h₀ hl hm
  constructor
  · linear_combination -V.u r * hl + U.u r * hm - (X.u r-Y.u r) * h₀
  · linear_combination -V.q r * hl + U.q r * hm - (X.q r-Y.q r) * h₀

end HawkingRadiation.Angular
