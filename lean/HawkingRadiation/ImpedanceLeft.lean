import HawkingRadiation.ImpedanceLead

/-! Real regular mode at negative energy. The left flux is oriented
outward, so both off-diagonal coefficients are nonnegative. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open Set Real Complex
open scoped Topology

def leftU (v : ℝ → ℝ) (a x r : ℝ) := ((L v a (I*√x)).u r).re
def leftQ (v : ℝ → ℝ) (a x r : ℝ) := -√x * ((L v a (I*√x)).p r).im

@[simp] theorem leftU_start (v : ℝ → ℝ) (a x : ℝ) : leftU v a x a = 1 := by
  simp [leftU,L]

@[simp] theorem leftQ_start (v : ℝ → ℝ) (a x : ℝ) : leftQ v a x a = 0 := by
  simp [leftQ,L]

variable {v : ℝ → ℝ} {a b x r : ℝ}

namespace Segment

variable (h : Segment a b v)
include h

theorem cleftU (x : ℝ) : ContinuousOn (leftU v a x) (Icc a b) :=
  continuous_re.comp_continuousOn (h.basisODE 1 0 (I*√x)).cu

theorem cleftQ (x : ℝ) : ContinuousOn (leftQ v a x) (Icc a b) :=
  continuousOn_const.mul (continuous_im.comp_continuousOn (h.basisODE 1 0 (I*√x)).cp)

theorem dleftU (x : ℝ) (hr : r ∈ Ioo a b) :
    HasDerivAt (leftU v a x) (v r * leftQ v a x r / r^2) r := by
  refine (reCLM.hasFDerivAt.comp_hasDerivAt r
    ((h.basisODE 1 0 (I*√x)).du r hr)).congr_deriv ?_
  simp only [leftQ,L,reCLM_apply,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im]
  ring

theorem dleftQ (hx : 0 < x) (hr : r ∈ Ioo a b) :
    HasDerivAt (leftQ v a x) (x * v r * r^2 * leftU v a x r) r := by
  refine ((imCLM.hasFDerivAt.comp_hasDerivAt r
    ((h.basisODE 1 0 (I*√x)).dp r hr)).const_mul (-√x)).congr_deriv ?_
  simp only [leftU,L,imCLM_apply,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,neg_im]
  linear_combination (v r * r^2 * (basis v a 1 0 (I*√x) |>.u r).re) * Real.sq_sqrt hx.le

theorem diagonal_neg (hx : 0 < x) (hr : r ∈ Icc a b) :
    (Z v a b r (I*√x)).re / √x =
      U v a (√x) (trace v a b (√x)) r * leftU v a x r := by
  have ha := left_mem_Icc.mpr h.order
  have hs := Real.sqrt_pos.mpr hx
  have hp := h.ratio_neg hs ha
  have he := h.normalized hs hr
  rw [he.1,Z,leftU,div_re]
  simp only [normSq_apply,(h.imaginary (√x) ha).2,I_mul_re,I_re,I_im,mul_im,
    (h.imaginary (√x) hr).1,mul_zero,zero_mul,one_mul,zero_add]
  field_simp
  simp

theorem left_positive (hx : 0 < x) (hr : r ∈ Icc a b) :
    1 ≤ leftU v a x r ∧ 0 ≤ leftQ v a x r := by
  have ha := left_mem_Icc.mpr h.order
  have hm : MonotoneOn (leftU v a x * leftQ v a x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((h.cleftU x).mul (h.cleftQ x))
    · rw [interior_Icc]
      exact fun _ ht => ((h.dleftU x ht).mul
        (h.dleftQ hx ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((h.dleftU x ht).mul (h.dleftQ hx ht)).deriv]
      have hv := h.speed t ht
      rw [show v t * leftQ v a x t / t^2 * leftQ v a x t =
        v t * leftQ v a x t ^ 2 / t^2 by ring,
        show leftU v a x t * (x * v t * t^2 * leftU v a x t) =
        x * v t * t^2 * leftU v a x t ^ 2 by ring]
      positivity
  have hp (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ leftU v a x s * leftQ v a x s := by
    simpa using hm ha hs hs.1
  have hn : MonotoneOn (fun s => leftU v a x s ^ 2) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((h.cleftU x).pow 2)
    · rw [interior_Icc]
      exact fun _ ht => ((h.dleftU x ht).fun_pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      erw [((h.dleftU x ht).fun_pow 2).deriv]
      norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      convert div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.speed t ht))
        (hp t (Ioo_subset_Icc_self ht))) (sq_nonneg t) using 1
      ring
  have hl (s : ℝ) (hs : s ∈ Icc a b) : 1 ≤ leftU v a x s ^ 2 := by
    simpa using hn ha hs hs.1
  have h₀ : 0 < leftU v a x r := by
    by_contra! hle
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hr.1
      ((h.cleftU x).mono (Icc_subset_Icc_right hr.2)) (show (0:ℝ) ∈ Icc
        (leftU v a x r) (leftU v a x a) from ⟨hle,by simp⟩)
    have hh := hl s ⟨hs.1,hs.2.trans hr.2⟩
    norm_num [he] at hh
  exact ⟨by nlinarith [hl r hr], nonneg_of_mul_nonneg_right (hp r hr) h₀⟩

end Segment
end HawkingRadiation.Uniform.Weyl
