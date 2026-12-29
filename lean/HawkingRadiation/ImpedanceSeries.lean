import HawkingRadiation.FiniteFlow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Complex frequency dependence for a continuous radial first-order system.
The same Volterra series works on every finite interval, with no choice
of terminal radius in the definition. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter Metric
open scoped Topology

namespace Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def coeff (F : ℝ → E →L[ℂ] E) (a : ℝ) (y : E) : ℕ → ℝ → E
  | 0 => fun _ => y
  | n+1 => fun r => ∫ s in a..r, F s (coeff F a y n s)

def flow (F : ℝ → E →L[ℂ] E) (a : ℝ) (y : E) (k : ℂ) (r : ℝ) :=
  ∑' n : ℕ, k^n • coeff F a y n r

variable {F : ℝ → E →L[ℂ] E} {a b C : ℝ} (y : E)
  (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))

include hab hc

omit [CompleteSpace E] in
lemma cont_coeff (n : ℕ) : ContinuousOn (coeff F a y n) (Icc a b) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) (f := fun s => F s (coeff F a y n s))
      (by rw [uIcc_of_le hab]; exact (hc.clm_apply ih).integrableOn_Icc)
    rw [uIcc_of_le hab] at h
    exact h

lemma deriv_coeff (n : ℕ) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (coeff F a y (n+1)) (F r (coeff F a y n r)) r := by
  have hh := hc.clm_apply (cont_coeff y hab hc n)
  have hi := hh.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right
    ((hh.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    (hi.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hi.continuousAt (isOpen_Ioo.mem_nhds hr))

omit hc [CompleteSpace E] in
lemma bound (hC : ∀ t ∈ Icc a b, ‖F t‖ ≤ C) (n : ℕ) (r : ℝ) (hr : r ∈ Icc a b) :
    ‖coeff F a y n r‖ ≤ ‖y‖ * C^n * (r-a)^n / (n.factorial:ℝ) := by
  have hC₀ := (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hab))
  induction n generalizing r with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    let d := ‖y‖ * C^(n+1) / (n.factorial:ℝ)
    have h : ‖∫ s in a..r, F s (coeff F a y n s)‖ ≤ ∫ s in a..r, d * (s-a)^n := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (.of_forall ?_)
        ((show Continuous (fun s => d * (s-a)^n) by fun_prop).intervalIntegrable _ _)
      intro s hs
      have hs' : s ∈ Icc a b := ⟨hs.1.le,hs.2.trans hr.2⟩
      refine ((F s).le_of_opNorm_le (hC s hs') _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih s hs') hC₀).trans_eq ?_
      unfold d
      ring
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x^n),
      integral_pow,sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero] at h
    refine h.trans_eq ?_
    unfold d
    rw [Nat.factorial_succ]
    push_cast
    field_simp

omit hc [CompleteSpace E] in
lemma majorant (hC : ∀ t ∈ Icc a b, ‖F t‖ ≤ C) (n : ℕ) {r : ℝ} (hr : r ∈ Icc a b)
    {k : ℂ} {K : ℝ} (hk : ‖k‖ ≤ K) :
    ‖k^n • coeff F a y n r‖ ≤ ‖y‖ * ((K*C*(b-a))^n / (n.factorial:ℝ)) := by
  have hC₀ := (norm_nonneg _).trans (hC a (left_mem_Icc.mpr hab))
  have hK := (norm_nonneg _).trans hk
  rw [norm_smul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hk n)
    (bound y hab hC n r hr) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,mul_pow,show ‖y‖ * (K^n*C^n*(b-a)^n / (n.factorial:ℝ)) =
    K^n*(‖y‖ * C^n * (b-a)^n / (n.factorial:ℝ)) by ring]
  gcongr
  · exact sub_nonneg.mpr hr.1
  · exact hr.2

lemma diff {r : ℝ} (hr : r ∈ Icc a b) :
    Differentiable ℂ (fun k => flow F a y k r) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  intro k
  let K := ‖k‖ + 1
  have hu := (Real.summable_pow_div_factorial (K*C*(b-a))).mul_left ‖y‖
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n (z : ℂ) => z^n • coeff F a y n r)
    hu (fun n => by fun_prop) (isOpen_ball (x := (0:ℂ)) (ε := K)) ?_).differentiableAt ?_
  · intro n z hz
    rw [mem_ball,dist_zero_right] at hz
    exact majorant y hab hC n hr hz.le
  · apply isOpen_ball.mem_nhds
    rw [mem_ball,dist_zero_right]
    unfold K
    linarith

lemma cont (k : ℂ) : ContinuousOn (flow F a y k) (Icc a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact continuousOn_tsum (fun n => continuousOn_const.smul (cont_coeff y hab hc n))
    ((Real.summable_pow_div_factorial (‖k‖*C*(b-a))).mul_left ‖y‖)
    (fun n _ hr => majorant y hab hC n hr le_rfl)

omit hab hc [CompleteSpace E] in
lemma start (k : ℂ) : flow F a y k a = y := by
  unfold flow
  rw [tsum_eq_single 0]
  · simp [coeff]
  · rintro (_|n) h
    · exact (h rfl).elim
    · simp [coeff]

lemma deriv_flow (k : ℂ) {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (flow F a y k) (k • F r (flow F a y k r)) r := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let G (n : ℕ) (s : ℝ) := k^n • coeff F a y n s
  let D (n : ℕ) (s : ℝ) := (k • F s) (G n s)
  have hu := (Real.summable_pow_div_factorial (‖k‖*C*(b-a))).mul_left ‖y‖
  have hs (s : ℝ) (hs : s ∈ Icc a b) : Summable (fun n => G n s) :=
    .of_norm_bounded hu (fun n => majorant y hab hC n hs le_rfl)
  have hd : HasDerivAt (fun s => ∑' n, G (n+1) s) (∑' n, D n r) r := by
    refine hasDerivAt_tsum_of_isPreconnected (hu.mul_left (‖k‖*C))
      isOpen_Ioo (convex_Ioo a b).isPreconnected ?_ ?_ hr
      ((summable_nat_add_iff 1).mpr (hs r (Ioo_subset_Icc_self hr))) hr
    · intro n s h
      refine ((deriv_coeff y hab hc n h).const_smul (k^(n+1))).congr_deriv ?_
      simp [D,G,pow_succ,smul_smul]
    · intro n s h
      have h' := Ioo_subset_Icc_self h
      exact ((k • F s).le_of_opNorm_le (by rw [norm_smul]; gcongr; exact hC s h') _).trans
        (mul_le_mul_of_nonneg_left (majorant y hab hC n h' le_rfl)
          (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC s h'))))
  rw [show (∑' n, D n r) = k • F r (flow F a y k r) from
    ((k • F r).map_tsum (hs r (Ioo_subset_Icc_self hr))).symm] at hd
  refine (hd.const_add y).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s h
  change (∑' n, G n s) = _
  rw [(hs s (Ioo_subset_Icc_self h)).tsum_eq_zero_add]
  simp [G,coeff]

end Volterra
end HawkingRadiation.Uniform
