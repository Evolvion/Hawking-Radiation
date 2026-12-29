import HawkingRadiation.ImpedancePoisson
import HawkingRadiation.HeatLeadLimit

/-! Identification at negative energy and a Poisson mass bound independent
of the terminal radius. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Complex
open scoped Topology ComplexConjugate

def trace (v : ℝ → ℝ) (a b σ : ℝ) := (Z v a b a (I*σ)).re

def negPair (v : ℝ → ℝ) (a σ d : ℝ) :=
  combine (L v a (I*σ)) (M v a (I*σ)) d I

def U (v : ℝ → ℝ) (a σ d r : ℝ) := ((negPair v a σ d).u r).re/σ
def Q (v : ℝ → ℝ) (a σ d r : ℝ) := ((negPair v a σ d).p r).im

@[simp] theorem startU (v : ℝ → ℝ) (a σ d : ℝ) : U v a σ d a = d/σ := by
  simp [U,negPair,combine,L,M]
@[simp] theorem startQ (v : ℝ → ℝ) (a σ d : ℝ) : Q v a σ d a = 1 := by
  simp [Q,negPair,combine,L,M]

variable {a b r σ : ℝ} {v : ℝ → ℝ}

namespace Segment

variable (h : Segment a b v)
include h

theorem imaginary (σ : ℝ) (hr : r ∈ Icc a b) :
    ((R v a b (I*σ)).u r).im = 0 ∧ ((R v a b (I*σ)).p r).re = 0 := by
  have he := h.mirrorR (I*σ) hr
  rw [show -conj (I*σ) = I*σ by simp] at he
  have h₁ := congrArg Complex.im he.1
  have h₂ := congrArg Complex.re he.2
  rw [conj_im] at h₁
  rw [neg_re,conj_re] at h₂
  constructor <;> linarith

theorem current_neg (σ : ℝ) (hr : r ∈ Icc a b) :
    J (R v a b (I*σ)) r = ((R v a b (I*σ)).u r).re * ((R v a b (I*σ)).p r).im := by
  simp [J,(h.imaginary σ hr).2]

theorem ratio_neg (hs : 0 < σ) (hr : r ∈ Icc a b) :
    ((R v a b (I*σ)).p r).im ≠ 0 := by
  intro he
  have hj := h.rflux (k := I*σ) (by simpa using hs.le) hr
  rw [h.current_neg σ hr,he,mul_zero] at hj
  exact lt_irrefl _ hj

theorem at_wall (hs : 0 < σ) :
    trace v a b σ = ((R v a b (I*σ)).u a).re / ((R v a b (I*σ)).p a).im := by
  have ha := left_mem_Icc.mpr h.order
  have hp := h.ratio_neg hs ha
  simp only [trace,Z,L,basis_u,mul_one,div_re,I_mul_re,I_mul_im,normSq_apply,
    (h.imaginary σ ha).2,mul_zero,zero_add]
  field_simp
  simp

theorem negODE (σ d : ℝ) : ODE v a b (I*σ) (negPair v a σ d) :=
  (h.basisODE 1 0 _).lin (h.basisODE 0 1 _) _ _

theorem dU (hs : 0 < σ) (d : ℝ) (hr : r ∈ Ioo a b) :
    HasDerivAt (U v a σ d) (-(v r * Q v a σ d r / r^2)) r := by
  refine ((reCLM.hasFDerivAt.comp_hasDerivAt r
    ((h.negODE σ d).du r hr)).div_const σ).congr_deriv ?_
  simp only [Q,reCLM_apply,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  have hp := h.left.trans hr.1
  field_simp
  ring

theorem dQ (_hs : 0 < σ) (d : ℝ) (hr : r ∈ Ioo a b) :
    HasDerivAt (Q v a σ d) (-(σ^2 * v r * r^2 * U v a σ d r)) r := by
  refine (imCLM.hasFDerivAt.comp_hasDerivAt r
    ((h.negODE σ d).dp r hr)).congr_deriv ?_
  simp only [U,imCLM_apply,neg_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  field_simp
  ring

theorem cU (σ d : ℝ) : ContinuousOn (U v a σ d) (Icc a b) :=
  (continuous_re.comp_continuousOn (h.negODE σ d).cu).div_const _
theorem cQ (σ d : ℝ) : ContinuousOn (Q v a σ d) (Icc a b) :=
  continuous_im.comp_continuousOn (h.negODE σ d).cp

theorem normalized (hs : 0 < σ) (hr : r ∈ Icc a b) :
    U v a σ (trace v a b σ) r = ((R v a b (I*σ)).u r).re /
      ((R v a b (I*σ)).p a).im / σ ∧
    Q v a σ (trace v a b σ) r = ((R v a b (I*σ)).p r).im /
      ((R v a b (I*σ)).p a).im := by
  let Y := R v a b (I*σ)
  have hy : ODE v a b (I*σ) Y := h.rightODE _
  have ha := left_mem_Icc.mpr h.order
  have hp : (Y.p a).im ≠ 0 := h.ratio_neg hs ha
  have hu : (Y.u a).im = 0 := (h.imaginary σ ha).1
  have hq : (Y.p a).re = 0 := (h.imaginary σ ha).2
  have he := h.unique (r := r) (h.negODE σ (trace v a b σ))
    (hy.lin hy (((Y.p a).im:ℂ)⁻¹) 0) ha
  have h₁ : (negPair v a σ (trace v a b σ)).u a =
      (combine Y Y (((Y.p a).im:ℂ)⁻¹) 0).u a := by
    rw [h.at_wall hs]
    change (negPair v a σ ((Y.u a).re/(Y.p a).im)).u a = _
    simp only [negPair,combine,L,M,basis_u,mul_one,mul_zero,zero_mul,add_zero,ofReal_div]
    rw [inv_mul_eq_div,show ((Y.u a).re : ℂ) = Y.u a by apply Complex.ext <;> simp [hu]]
  have h₂ : (negPair v a σ (trace v a b σ)).p a =
      (combine Y Y (((Y.p a).im:ℂ)⁻¹) 0).p a := by
    simp only [negPair,combine,L,M,basis_p,mul_one,mul_zero,zero_mul,zero_add,add_zero]
    rw [inv_mul_eq_div,eq_div_iff (ofReal_ne_zero.mpr hp)]
    apply Complex.ext <;> simp [hq]
  obtain ⟨hu',hp'⟩ := he h₁ h₂ hr
  unfold U Q
  rw [hu',hp']
  simp only [combine,zero_mul,add_zero,inv_mul_eq_div,div_ofReal_re,div_ofReal_im,Y,and_self]

theorem lead (hs : 0 < σ) :
    Heat.Lead a b v (U v a σ (trace v a b σ)) (Q v a σ (trace v a b σ)) (σ^2) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  refine ⟨h.left,h.order,pow_pos hs _,h.speed,⟨C,(norm_nonneg _).trans
    (hC a (left_mem_Icc.mpr h.order)),fun _ hr => (le_abs_self _).trans
      (hC _ (Ioo_subset_Icc_self hr))⟩,h.cU _ _,h.cQ _ _,
    fun _ hr => h.dU hs _ hr,fun _ hr => h.dQ hs _ hr,startQ _ _ _ _,?_⟩
  have he := h.normalized hs (right_mem_Icc.mpr h.order)
  rw [he.1,he.2,(h.terminal _).1,(h.terminal _).2,Real.sqrt_sq hs.le,I_mul_im,
    ← ofReal_pow,ofReal_re,one_re]
  field_simp

theorem trace_bound (hs : 0 < σ) (hr : r ∈ Icc a b) :
    (Z v a b r (I*σ)).re ≤ 1/r^2 := by
  let Y := R v a b (I*σ)
  have he := h.normalized hs hr
  have hd := (h.lead hs).diagonal_le hr
  rw [he.1,he.2,Real.sqrt_sq hs.le] at hd
  have hr₀ := h.left.trans_le hr.1
  have ha := h.ratio_neg hs (left_mem_Icc.mpr h.order)
  have hp := h.ratio_neg hs hr
  have hh : (Y.u r).re / (Y.p r).im ≤ 1/r^2 := by
    have e : ((Y.u r).re/(Y.p a).im/σ)/((Y.p r).im/(Y.p a).im) =
        (Y.u r).re/(Y.p r).im/σ := by
      unfold Y
      field_simp
    rw [e, show 1/(σ*r^2) = 1/r^2/σ by ring] at hd
    exact (div_le_div_iff_of_pos_right hs).mp hd
  have hj : 0 < J Y r := h.rflux (k := I*σ) (by simpa using hs.le) hr
  apply le_of_mul_le_mul_right _ hj
  refine (h.re_upper (k := I*σ) (by simpa using hs.le) hr).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hj.le)
  change ‖Y.u r‖^2 ≤ _
  have h₀ : (Y.u r).im = 0 := (h.imaginary σ hr).1
  have h₁ : J Y r = (Y.u r).re * (Y.p r).im := h.current_neg σ hr
  have h₂ : (Y.p r).im ≠ 0 := hp
  rw [← normSq_eq_norm_sq,normSq_apply,h₀,h₁]
  field_simp
  simp

theorem poisson_bound (hr : r ∈ Icc a b) (hs : 0 < σ) :
    IntegrableOn (fun k => density v a b r k / (k^2+σ^2)) (Ioi 0) ∧
    (∫ k in Ioi 0, density v a b r k / (k^2+σ^2)) ≤ π/(2*σ*r^2) := by
  obtain ⟨hi,he⟩ := h.poisson hr hs
  refine ⟨hi, he.trans_le ?_⟩
  refine (mul_le_mul_of_nonneg_left (h.trace_bound hs hr) (by positivity)).trans_eq ?_
  ring

end Segment
end HawkingRadiation.Uniform.Weyl
