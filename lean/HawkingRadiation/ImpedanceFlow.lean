import HawkingRadiation.ImpedanceSeries

/-! The radial transfer matrix with complex frequency. The field u and
the flux p = r²φ_y/k have a constant determinant. Evaluating it at either
end gives a terminal-value solution in the same entire basis. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Complex
open scoped Topology ComplexConjugate

structure Segment (a b : ℝ) (v : ℝ → ℝ) : Prop where
  left : 0 < a
  order : a ≤ b
  cont : ContinuousOn v (Icc a b)
  speed : ∀ r ∈ Ioo a b, 0 ≤ v r

structure Pair where
  u : ℝ → ℂ
  p : ℝ → ℂ

structure ODE (v : ℝ → ℝ) (a b : ℝ) (k : ℂ) (X : Pair) : Prop where
  cu : ContinuousOn X.u (Icc a b)
  cp : ContinuousOn X.p (Icc a b)
  du : ∀ r ∈ Ioo a b, HasDerivAt X.u (k * (v r / r^2 : ℝ) * X.p r) r
  dp : ∀ r ∈ Ioo a b, HasDerivAt X.p (-(k * (v r * r^2 : ℝ) * X.u r)) r

def mat (v : ℝ → ℝ) (r : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (((v r / r^2 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (-((v r * r^2 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)

def basis (v : ℝ → ℝ) (a : ℝ) (c d k : ℂ) : Pair :=
  ⟨fun r => (Volterra.flow (mat v) a (c,d) k r).1,
   fun r => (Volterra.flow (mat v) a (c,d) k r).2⟩

abbrev L (v : ℝ → ℝ) (a : ℝ) := basis v a 1 0
abbrev M (v : ℝ → ℝ) (a : ℝ) := basis v a 0 1

variable {a b r s : ℝ} {v : ℝ → ℝ} {X Y : Pair} {k : ℂ}

@[simp] theorem basis_u (v : ℝ → ℝ) (a : ℝ) (c d k : ℂ) :
    (basis v a c d k).u a = c := by simp [basis,Volterra.start]
@[simp] theorem basis_p (v : ℝ → ℝ) (a : ℝ) (c d k : ℂ) :
    (basis v a c d k).p a = d := by simp [basis,Volterra.start]

lemma Segment.mat_cont (h : Segment a b v) : ContinuousOn (mat v) (Icc a b) := by
  have hc : ContinuousOn (fun r : ℝ => r^2) (Icc a b) := by fun_prop
  have hh := Complex.continuous_ofReal.comp_continuousOn
    (h.cont.div hc fun r hr => (pow_pos (h.left.trans_le hr.1) 2).ne')
  have hj := Complex.continuous_ofReal.comp_continuousOn (h.cont.mul hc)
  unfold mat
  let f := (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (0 : (ℂ × ℂ) →L[ℂ] ℂ)
  let g := (0 : (ℂ × ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)
  refine ((hh.smul (continuousOn_const (c := f))).add
    (hj.neg.smul (continuousOn_const (c := g)))).congr ?_
  intro r _
  apply ContinuousLinearMap.ext
  intro x
  ext <;> simp [f,g]

theorem Segment.basisODE (h : Segment a b v) (c d k : ℂ) :
    ODE v a b k (basis v a c d k) := by
  have hc := Volterra.cont (c,d) h.order h.mat_cont k
  refine ⟨hc.fst,hc.snd,?_,?_⟩
  · intro r hr
    refine ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r
      (Volterra.deriv_flow (c,d) h.order h.mat_cont k hr)).congr_deriv ?_
    change k * (↑(v r/r^2) * _) = _
    rw [mul_assoc]
    rfl
  · intro r hr
    refine ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r
      (Volterra.deriv_flow (c,d) h.order h.mat_cont k hr)).congr_deriv ?_
    change k * (-↑(v r*r^2) * _) = _
    rw [neg_mul,mul_neg,mul_assoc]
    rfl

theorem Segment.entire (h : Segment a b v) (c d : ℂ) (hr : r ∈ Icc a b) :
    Differentiable ℂ (fun k => (Weyl.basis v a c d k).u r) ∧
    Differentiable ℂ (fun k => (Weyl.basis v a c d k).p r) := by
  have hd := Volterra.diff (c,d) h.order h.mat_cont hr
  exact ⟨hd.fst,hd.snd⟩

def W (X Y : Pair) (r : ℝ) := X.u r*Y.p r-X.p r*Y.u r

theorem ODE.wronskian (hx : ODE v a b k X) (hy : ODE v a b k Y)
    (hr : r ∈ Icc a b) : W X Y r = W X Y a := by
  have hd (s : ℝ) (hs : s ∈ Ioo a r) : HasDerivAt (W X Y) 0 s := by
    have hh : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le hr.2⟩
    refine ((((hx.du s hh).mul (hy.dp s hh)).sub
      ((hx.dp s hh).mul (hy.du s hh)))).congr_deriv ?_
    ring
  have hc := (hx.cu.mul hy.cp).sub (hx.cp.mul hy.cu)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := W X Y)
    hr.1 (hc.mono (Icc_subset_Icc_right hr.2)) hd intervalIntegrable_const
  simpa [sub_eq_zero] using he.symm

lemma Segment.det (h : Segment a b v) (k : ℂ) (hr : r ∈ Icc a b) :
    W (L v a k) (M v a k) r = 1 := by
  rw [(h.basisODE 1 0 k).wronskian (h.basisODE 0 1 k) hr]
  simp [W]

lemma Segment.unique (h : Segment a b v) (hx : ODE v a b k X) (hy : ODE v a b k Y)
    (hs : s ∈ Icc a b) (hu : X.u s = Y.u s) (hp : X.p s = Y.p s) (hr : r ∈ Icc a b) :
    X.u r = Y.u r ∧ X.p r = Y.p r := by
  have he (Z : Pair) (hz : ODE v a b k Z) : W X Z r = W Y Z r := by
    rw [hx.wronskian hz hr,hy.wronskian hz hr,← hx.wronskian hz hs,← hy.wronskian hz hs]
    simp [W,hu,hp]
  have hl := he _ (h.basisODE 1 0 k)
  have hm := he _ (h.basisODE 0 1 k)
  have hd := h.det k hr
  unfold L M W at hd
  unfold W at hl hm
  constructor
  · linear_combination -(basis v a 0 1 k).u r * hl + (basis v a 1 0 k).u r * hm
      - (X.u r - Y.u r) * hd
  · linear_combination -(basis v a 0 1 k).p r * hl + (basis v a 1 0 k).p r * hm
      - (X.p r - Y.p r) * hd

def combine (X Y : Pair) (c d : ℂ) : Pair :=
  ⟨fun r => c * X.u r + d * Y.u r, fun r => c * X.p r + d * Y.p r⟩

lemma ODE.lin (hx : ODE v a b k X) (hy : ODE v a b k Y) (c d : ℂ) :
    ODE v a b k (combine X Y c d) := by
  refine ⟨(continuousOn_const.mul hx.cu).add (continuousOn_const.mul hy.cu),
    (continuousOn_const.mul hx.cp).add (continuousOn_const.mul hy.cp),?_,?_⟩
  · intro r hr
    refine (((hx.du r hr).const_mul c).add ((hy.du r hr).const_mul d)).congr_deriv ?_
    simp only [combine]
    ring
  · intro r hr
    refine (((hx.dp r hr).const_mul c).add ((hy.dp r hr).const_mul d)).congr_deriv ?_
    simp only [combine]
    ring

def R (v : ℝ → ℝ) (a b : ℝ) (k : ℂ) : Pair :=
  combine (L v a k) (M v a k)
    ((M v a k).p b - I*b^2*(M v a k).u b)
    (I*b^2*(L v a k).u b - (L v a k).p b)

theorem Segment.rightODE (h : Segment a b v) (k : ℂ) :
    ODE v a b k (R v a b k) :=
  (h.basisODE 1 0 k).lin (h.basisODE 0 1 k) _ _

theorem Segment.terminal (h : Segment a b v) (k : ℂ) :
    (R v a b k).u b = 1 ∧ (R v a b k).p b = I*b^2 := by
  have hd := h.det k (right_mem_Icc.mpr h.order)
  unfold W at hd
  simp only [R,combine]
  constructor
  · linear_combination hd
  · linear_combination I*b^2 * hd

def reflect (X : Pair) : Pair := ⟨fun r => conj (X.u r), fun r => -conj (X.p r)⟩

lemma ODE.mirror (hx : ODE v a b k X) : ODE v a b (-conj k) (reflect X) := by
  have hc : Continuous (conj : ℂ → ℂ) := conjCLE.continuous
  have hd {f : ℝ → ℂ} {d : ℂ} {r : ℝ} (hf : HasDerivAt f d r) :
      HasDerivAt (fun x => conj (f x)) (conj d) r :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hf
  refine ⟨hc.comp_continuousOn hx.cu,(hc.comp_continuousOn hx.cp).neg,?_,?_⟩
  · intro r hr
    refine (hd (hx.du r hr)).congr_deriv ?_
    simp [reflect]
  · intro r hr
    refine (hd (hx.dp r hr)).neg.congr_deriv ?_
    simp [reflect]

lemma Segment.mirrorL (h : Segment a b v) (k : ℂ) (hr : r ∈ Icc a b) :
    (L v a (-conj k)).u r = conj ((L v a k).u r) ∧
    (L v a (-conj k)).p r = -conj ((L v a k).p r) :=
  h.unique (h.basisODE 1 0 _) (h.basisODE 1 0 k).mirror (left_mem_Icc.mpr h.order)
    (by simp [reflect]) (by simp [reflect]) hr

lemma Segment.mirrorR (h : Segment a b v) (k : ℂ) (hr : r ∈ Icc a b) :
    (R v a b (-conj k)).u r = conj ((R v a b k).u r) ∧
    (R v a b (-conj k)).p r = -conj ((R v a b k).p r) :=
  h.unique (h.rightODE _) (h.rightODE k).mirror (right_mem_Icc.mpr h.order)
    (by simp [reflect,(h.terminal _).1]) (by simp [reflect,(h.terminal _).2]) hr

end HawkingRadiation.Uniform.Weyl
