import HawkingRadiation.AngularExtended
import HawkingRadiation.ImpedanceSeries

/-!
# Entire angular transfer matrices on compact radial segments

Variation of constants in the zero-frequency basis makes the Volterra
generator proportional to the spectral parameter, here the square of
the frequency. No endpoint asymptotics are used in this construction.
-/
noncomputable section
namespace HawkingRadiation.Angular.Green
open Set Filter Complex HawkingRadiation.Uniform
open scoped Topology ComplexConjugate

structure Segment (e : Exterior) (Λ a b : ℝ) : Prop where
  left : 1 < a
  order : a ≤ b
  pos : 0 ≤ Λ

structure Pair where
  u : ℝ → ℂ
  p : ℝ → ℂ

def c (e : Exterior) (r : ℝ) := 1/(r^2*e.g r)
def d (e : Exterior) (Λ r : ℝ) := e.A r*Λ
def m (e : Exterior) (r : ℝ) := r^2/e.g r

structure ODE (e : Exterior) (Λ a b : ℝ) (k : ℂ) (X : Pair) : Prop where
  cu : ContinuousOn X.u (Icc a b)
  cp : ContinuousOn X.p (Icc a b)
  du : ∀ r ∈ Ioo a b, HasDerivAt X.u (c e r * X.p r) r
  dp : ∀ r ∈ Ioo a b, HasDerivAt X.p ((d e Λ r - k^2*m e r) * X.u r) r

variable {e : Exterior} {Λ a b r s : ℝ} {k : ℂ} {X Y : Pair}

def W (X Y : Pair) (r : ℝ) := X.u r*Y.p r-X.p r*Y.u r

theorem ODE.wronskian (hx : ODE e Λ a b k X) (hy : ODE e Λ a b k Y)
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

def lift {e : Exterior} {Λ w : ℝ} (U : Mode e Λ w) : Pair :=
  ⟨fun r => U.u r,fun r => U.q r⟩

lemma Segment.lifted (h : Segment e Λ a b) {w : ℝ} (U : Mode e Λ w) :
    ODE e Λ a b w (lift U) := by
  refine ⟨fun r hr => (Complex.continuous_ofReal.continuousAt.comp
      (U.du _ (h.left.trans_le hr.1)).continuousAt).continuousWithinAt,
    fun r hr => (Complex.continuous_ofReal.continuousAt.comp
      (U.dq _ (h.left.trans_le hr.1)).continuousAt).continuousWithinAt,?_,?_⟩
  · intro r hr
    refine (U.du r (h.left.trans hr.1)).ofReal_comp.congr_deriv ?_
    simp only [c,lift,ofReal_div,ofReal_one]
    ring
  · intro r hr
    refine (U.dq r (h.left.trans hr.1)).ofReal_comp.congr_deriv ?_
    simp only [d,m,lift,ofReal_div,ofReal_mul,ofReal_sub,ofReal_pow]
    ring

abbrev U (e : Exterior) (Λ : ℝ) := lift (basis e Λ 1 0 0)
abbrev V (e : Exterior) (Λ : ℝ) := lift (basis e Λ 0 1 0)

lemma unitW {r : ℝ} (hr : 1 < r) (e : Exterior) (Λ : ℝ) :
    W (U e Λ) (V e Λ) r = 1 := by
  have hf := (basis e Λ 1 0 0).flux_eq (basis e Λ 0 1 0) (by norm_num : (1:ℝ) < 2) hr
  simp only [Mode.flux,(basis_start e Λ 1 0 0).1,(basis_start e Λ 1 0 0).2,
    (basis_start e Λ 0 1 0).1,(basis_start e Λ 0 1 0).2,mul_one,mul_zero,sub_zero] at hf
  simp only [U,V,W,lift]
  exact_mod_cast hf

def mat (e : Exterior) (Λ r : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (((U e Λ).u r • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    ((V e Λ).u r • ContinuousLinearMap.snd ℂ ℂ ℂ)).smulRight
    (m e r * (V e Λ).u r,-(m e r * (U e Λ).u r))

def col (e : Exterior) (Λ a : ℝ) (y : ℂ × ℂ) (k : ℂ) : Pair :=
  let f := Volterra.flow (mat e Λ) a y (k^2)
  ⟨fun r => (U e Λ).u r * (f r).1 + (V e Λ).u r * (f r).2,
   fun r => (U e Λ).p r * (f r).1 + (V e Λ).p r * (f r).2⟩

abbrev L (e : Exterior) (Λ a : ℝ) := col e Λ a (1,0)
abbrev M (e : Exterior) (Λ a : ℝ) := col e Λ a (0,1)

namespace Segment
variable (h : Segment e Λ a b)
include h

lemma base : ODE e Λ a b 0 (U e Λ) ∧ ODE e Λ a b 0 (V e Λ) := by
  simpa only [ofReal_zero] using And.intro (h.lifted (basis e Λ 1 0 0)) (h.lifted (basis e Λ 0 1 0))

lemma mat_cont : ContinuousOn (mat e Λ) (Icc a b) := by
  have hu := h.base.1.cu
  have hv := h.base.2.cu
  have hm : ContinuousOn (fun r => (m e r : ℂ)) (Icc a b) := by
    intro r hr
    have hr' := h.left.trans_le hr.1
    exact (continuous_ofReal.continuousAt.comp ((continuousAt_id.pow 2).div
      (e.dg hr').continuousAt (e.speed_bounds hr').1.ne')).continuousWithinAt
  have hf := (hu.smul (continuousOn_const (c := ContinuousLinearMap.fst ℂ ℂ ℂ))).add
    (hv.smul (continuousOn_const (c := ContinuousLinearMap.snd ℂ ℂ ℂ)))
  exact ((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)).continuous.comp_continuousOn hf).clm_apply ((hm.mul hv).prodMk (hm.mul hu).neg)

lemma solution (y : ℂ × ℂ) (k : ℂ) : ODE e Λ a b k (col e Λ a y k) := by
  have hc := Volterra.cont y h.order h.mat_cont (k^2)
  obtain ⟨hu,hv⟩ := h.base
  refine ⟨(hu.cu.mul hc.fst).add (hv.cu.mul hc.snd),
    (hu.cp.mul hc.fst).add (hv.cp.mul hc.snd),?_,?_⟩
  all_goals
    intro r hr
    have hd := Volterra.deriv_flow y h.order h.mat_cont (k^2) hr
    have h₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
    have h₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  · refine (((hu.du r hr).mul h₁).add ((hv.du r hr).mul h₂)).congr_deriv ?_
    simp [col,mat]
    ring
  · refine (((hu.dp r hr).mul h₁).add ((hv.dp r hr).mul h₂)).congr_deriv ?_
    simp [col,mat]
    have he := unitW (h.left.trans hr.1) e Λ
    unfold W at he
    let f := Volterra.flow (mat e Λ) a y (k^2) r
    linear_combination -(k^2*m e r*((U e Λ).u r * f.1 + (V e Λ).u r * f.2))*he

lemma entire (y : ℂ × ℂ) (hr : r ∈ Icc a b) :
    Differentiable ℂ (fun k => (col e Λ a y k).u r) ∧
    Differentiable ℂ (fun k => (col e Λ a y k).p r) := by
  have ht := (Volterra.diff y h.order h.mat_cont hr).comp (show Differentiable ℂ (fun k : ℂ => k^2) by fun_prop)
  exact ⟨(ht.fst.const_mul _).add (ht.snd.const_mul _),
    (ht.fst.const_mul _).add (ht.snd.const_mul _)⟩

lemma det (k : ℂ) (hr : r ∈ Icc a b) :
    W (L e Λ a k) (M e Λ a k) r = 1 := by
  rw [(h.solution _ k).wronskian (h.solution _ k) hr]
  simpa [W,L,M,col,Volterra.start] using unitW h.left e Λ


lemma unique (hx : ODE e Λ a b k X) (hy : ODE e Λ a b k Y)
    (hs : s ∈ Icc a b) (hu : X.u s = Y.u s) (hp : X.p s = Y.p s) (hr : r ∈ Icc a b) :
    X.u r = Y.u r ∧ X.p r = Y.p r := by
  have he (Z : Pair) (hz : ODE e Λ a b k Z) : W X Z r = W Y Z r := by
    rw [hx.wronskian hz hr,hy.wronskian hz hr,← hx.wronskian hz hs,← hy.wronskian hz hs]
    simp [W,hu,hp]
  have hl := he _ (h.solution (1,0) k)
  have hm := he _ (h.solution (0,1) k)
  have hd := h.det k hr
  unfold L M W at hd
  unfold W at hl hm
  constructor
  · linear_combination -(M e Λ a k).u r * hl + (L e Λ a k).u r * hm
      - (X.u r - Y.u r) * hd
  · linear_combination -(M e Λ a k).p r * hl + (L e Λ a k).p r * hm
      - (X.p r - Y.p r) * hd

end Segment

def combine (X Y : Pair) (f g : ℂ) : Pair :=
  ⟨fun r => f * X.u r + g * Y.u r, fun r => f * X.p r + g * Y.p r⟩

lemma ODE.lin (hx : ODE e Λ a b k X) (hy : ODE e Λ a b k Y) (f g : ℂ) :
    ODE e Λ a b k (combine X Y f g) := by
  refine ⟨(continuousOn_const.mul hx.cu).add (continuousOn_const.mul hy.cu),
    (continuousOn_const.mul hx.cp).add (continuousOn_const.mul hy.cp),?_,?_⟩
  · intro r hr
    refine (((hx.du r hr).const_mul f).add ((hy.du r hr).const_mul g)).congr_deriv ?_
    simp only [combine]
    ring
  · intro r hr
    refine (((hx.dp r hr).const_mul f).add ((hy.dp r hr).const_mul g)).congr_deriv ?_
    simp only [combine]
    ring

def reflect (X : Pair) : Pair := ⟨fun r => conj (X.u r), fun r => conj (X.p r)⟩

lemma ODE.mirror (hx : ODE e Λ a b k X) : ODE e Λ a b (-conj k) (reflect X) := by
  have hc : Continuous (conj : ℂ → ℂ) := conjCLE.continuous
  have hd {f : ℝ → ℂ} {d : ℂ} {r : ℝ} (hf : HasDerivAt f d r) :
      HasDerivAt (fun x => conj (f x)) (conj d) r :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r hf
  refine ⟨hc.comp_continuousOn hx.cu,hc.comp_continuousOn hx.cp,?_,?_⟩
  · intro r hr
    refine (hd (hx.du r hr)).congr_deriv ?_
    simp [reflect]
  · intro r hr
    refine (hd (hx.dp r hr)).congr_deriv ?_
    simp [reflect]

/-- Wave with unit field and signed free-lead momentum at an endpoint. -/
def wave (e : Exterior) (Λ a s η : ℝ) (k : ℂ) :=
  combine (L e Λ a k) (M e Λ a k)
    ((M e Λ a k).p s - I*k*η*(M e Λ a k).u s)
    (I*k*η*(L e Λ a k).u s - (L e Λ a k).p s)

abbrev leftWave (e : Exterior) (Λ a : ℝ) := wave e Λ a a (-(a^2))
abbrev rightWave (e : Exterior) (Λ a b : ℝ) := wave e Λ a b (b^2)

namespace Segment
variable (h : Segment e Λ a b)
include h

lemma waveODE (k : ℂ) (s η : ℝ) : ODE e Λ a b k (wave e Λ a s η k) :=
  (h.solution _ k).lin (h.solution _ k) _ _

lemma anchor (k : ℂ) (hs : s ∈ Icc a b) (η : ℝ) :
    (wave e Λ a s η k).u s = 1 ∧ (wave e Λ a s η k).p s = I*k*η := by
  have hd := h.det k hs
  unfold W at hd
  simp only [wave,combine]
  constructor
  · linear_combination hd
  · linear_combination I*k*η*hd

lemma mirror (k : ℂ) (hs : s ∈ Icc a b) (η : ℝ) (hr : r ∈ Icc a b) :
    (wave e Λ a s η (-conj k)).u r = conj ((wave e Λ a s η k).u r) ∧
    (wave e Λ a s η (-conj k)).p r = conj ((wave e Λ a s η k).p r) :=
  h.unique (h.waveODE _ _ _) (h.waveODE k _ _).mirror hs
    (by simp [reflect,(h.anchor _ hs η).1]) (by simp [reflect,(h.anchor _ hs η).2]) hr

lemma wave_entire (hs : s ∈ Icc a b) (η : ℝ) (hr : r ∈ Icc a b) :
    Differentiable ℂ (fun k => (wave e Λ a s η k).u r) ∧
    Differentiable ℂ (fun k => (wave e Λ a s η k).p r) := by
  have hl := h.entire (1,0) hs
  have hm := h.entire (0,1) hs
  have ht : Differentiable ℂ (fun k : ℂ => I*k*η) := by fun_prop
  have hf := hm.2.sub (ht.mul hm.1)
  have hg := (ht.mul hl.1).sub hl.2
  exact ⟨(hf.mul (h.entire (1,0) hr).1).add (hg.mul (h.entire (0,1) hr).1),
    (hf.mul (h.entire (1,0) hr).2).add (hg.mul (h.entire (0,1) hr).2)⟩

end Segment
end HawkingRadiation.Angular.Green
