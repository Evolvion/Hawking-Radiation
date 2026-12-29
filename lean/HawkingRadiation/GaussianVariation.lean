import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two-sided variation factor in the Gaussian comparison. -/
noncomputable section
namespace HawkingRadiation.Uniform
open MeasureTheory Set Real Filter
open scoped Topology

private def kernel (u α : ℝ) := u/(cos α^2+u^2*sin α^2)

private lemma den_pos {u : ℝ} (hu : 0 < u) (α : ℝ) :
    0 < cos α^2+u^2*sin α^2 := by
  by_cases hc : cos α = 0
  · have hs : sin α^2 = 1 := by rw [sin_sq, hc]; ring
    rw [hs]
    positivity
  · positivity

private lemma kernel_continuous {u : ℝ} (hu : 0 < u) : Continuous (kernel u) := by
  exact continuous_const.div (by fun_prop) (fun α => (den_pos hu α).ne')

private lemma kernel_integral {u : ℝ} (hu : 0 < u) :
    (∫ α in (0:ℝ)..π/2, kernel u α) = π/2 := by
  let f (α : ℝ) := arctan (u*tan α)
  have hd (α : ℝ) (ha : α ∈ Ioo 0 (π/2)) :
      HasDerivAt f (kernel u α) α := by
    have hc : 0 < cos α := cos_pos_of_mem_Ioo
      ⟨(neg_lt_zero.mpr pi_div_two_pos).trans ha.1, ha.2⟩
    have ht := ((hasDerivAt_tan hc.ne').const_mul u).arctan
    refine ht.congr_deriv ?_
    unfold kernel
    rw [tan_eq_sin_div_cos]
    have hn := den_pos hu α
    field_simp
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt f 0 := continuous_arctan.continuousAt.comp
      ((continuousAt_tan.mpr (by simp : cos 0 ≠ 0)).const_mul u)
    simpa [f] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
  have hp : Tendsto f (𝓝[<] (π/2)) (𝓝 (π/2)) :=
    (tendsto_arctan_atTop.comp
      (tendsto_tan_pi_div_two.const_mul_atTop hu)).mono_right nhdsWithin_le_nhds
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto pi_div_two_pos hd
    ((kernel_continuous hu).intervalIntegrable _ _) ht hp, sub_zero]

def variationRatio (u v α : ℝ) :=
  ((1-u^2)*cos α^2 / (1-(1-u^2)*cos α^2)) *
  ((1-v^2)*sin α^2 / (1-(1-v^2)*sin α^2))

private lemma partial_fractions {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (α : ℝ) :
    (1-u^2*v^2)*variationRatio u v α =
      (1-u^2*v^2) - u*(1-v^2)*kernel u⁻¹ α - v*(1-u^2)*kernel v α := by
  have hp := den_pos hv α
  have hq : 0 < sin α^2+u^2*cos α^2 := by
    by_cases hc : sin α = 0
    · have hh : cos α^2 = 1 := by simpa [hc] using sin_sq_add_cos_sq α
      rw [hh]
      positivity
    · positivity
  have he : kernel u⁻¹ α = u/(sin α^2+u^2*cos α^2) := by
    unfold kernel
    have hn := den_pos (inv_pos.mpr hu) α
    rw [div_eq_div_iff hn.ne' hq.ne']
    field_simp
    ring
  unfold variationRatio
  rw [he, show 1-(1-u^2)*cos α^2 = sin α^2 + u^2*cos α^2 by
    linarith [sin_sq_add_cos_sq α],
    show 1-(1-v^2)*sin α^2 = cos α^2 + v^2*sin α^2 by linarith [sin_sq_add_cos_sq α]]
  unfold kernel
  field_simp
  rw [sin_sq]
  ring

private lemma reduced_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u*v < 1) :
    (∫ α in (0:ℝ)..π/2, variationRatio u v α) = π/2*((1-u)*(1-v)/(1+u*v)) := by
  have hc : 0 < 1-u^2*v^2 := by
    rw [← mul_pow]
    nlinarith [mul_pos hu hv]
  have hi : IntervalIntegrable (fun _ => 1-u^2*v^2) volume 0 (π/2) :=
    continuous_const.intervalIntegrable _ _
  have hx := ((kernel_continuous (inv_pos.mpr hu)).intervalIntegrable (μ := volume)
    0 (π/2)).const_mul (u*(1-v^2))
  have hy := ((kernel_continuous hv).intervalIntegrable (μ := volume)
    0 (π/2)).const_mul (v*(1-u^2))
  apply mul_left_cancel₀ hc.ne'
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [partial_fractions hu hv]
  erw [intervalIntegral.integral_sub (hi.sub hx) hy, intervalIntegral.integral_sub hi hx,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul (u*(1-v^2)),
      intervalIntegral.integral_const_mul (v*(1-u^2)), kernel_integral hv, kernel_integral (inv_pos.mpr hu),
      smul_eq_mul]
  field_simp
  ring

/-- The angular representation for the two inward reflection ratios. -/
theorem variation_identity {l r : ℝ} (hl : l ∈ Ico (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1) :
    1 / π * (∫ α in (0:ℝ)..π/2,
      variationRatio ((1-l)/(1+l)) ((1-r)/(1+r)) α) = l*r/(1+l*r) := by
  by_cases hl0 : l = 0
  · simp [hl0, variationRatio]
  by_cases hr0 : r = 0
  · simp [hr0, variationRatio]
  have hlp : 0 < l := lt_of_le_of_ne hl.1 (Ne.symm hl0)
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  have hu : 0 < (1-l)/(1+l) := div_pos (sub_pos.mpr hl.2) (by positivity)
  have hv : 0 < (1-r)/(1+r) := div_pos (sub_pos.mpr hr.2) (by positivity)
  have hu' : (1-l)/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hv' : (1-r)/(1+r) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have huv := (mul_le_of_le_one_left hv.le hu'.le).trans_lt hv'
  rw [reduced_integral hu hv huv, ← mul_assoc, show 1 / π * (π/2) = 1/2 by field_simp,
    ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

/-- Both angular fractions are convergent sums of nonnegative powers. -/
theorem variation_series {u x : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => ((1-u^2)*x)^(n+1)) ((1-u^2)*x / (1-(1-u^2)*x)) := by
  have ha : 0 ≤ 1-u^2 := by nlinarith [hu.1, hu.2]
  have hb : (1-u^2)*x < 1 := by
    exact (mul_le_of_le_one_right ha hx.2).trans_lt (by nlinarith [hu.1])
  simpa only [pow_succ' ((1-u^2)*x), div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one (mul_nonneg ha hx.1) hb).mul_left ((1-u^2)*x)

end HawkingRadiation.Uniform
