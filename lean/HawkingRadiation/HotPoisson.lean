import HawkingRadiation.HotLead
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Upper-half-plane Poisson formula for a bounded, zero-free lead amplitude
with even boundary modulus. Use the harmonic disc mean for log modulus,
then take radial limits before changing variables. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter InnerProductSpace Metric
open scoped Topology

private def cayley (σ : ℝ) (z : ℂ) := Complex.I * σ * (1-z)/(1+z)

private lemma cayley_ne {z : ℂ} (hz : ‖z‖ < 1) : 1+z ≠ 0 := by
  intro he
  rw [show z = -1 from eq_neg_of_add_eq_zero_right he] at hz
  simp at hz

private lemma cayley_im {z : ℂ} {σ : ℝ} (hs : 0 < σ) (hz : ‖z‖ < 1) :
    0 < (cayley σ z).im := by
  have hp := Complex.normSq_pos.mpr (cayley_ne hz)
  have he : (cayley σ z).im = σ*(1-‖z‖^2)/Complex.normSq (1+z) := by
    unfold cayley
    rw [Complex.div_im, ← sub_div, ← Complex.normSq_eq_norm_sq]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  rw [he]
  exact div_pos (mul_pos hs (by nlinarith [norm_nonneg z])) hp

private lemma cayley_analytic {z : ℂ} {σ : ℝ} (hz : 1+z ≠ 0) :
    AnalyticAt ℂ (cayley σ) z := by
  exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
    (analyticAt_const.add analyticAt_id) hz

private lemma cayley_boundary {θ : ℝ} (hθ : θ ∈ Ioo (-π) π) (σ : ℝ) :
    1+circleMap 0 1 θ ≠ 0 ∧ cayley σ (circleMap 0 1 θ) = ↑(σ*tan (θ/2)) := by
  have hθ' : θ/2 ∈ Ioo (-(π/2)) (π/2) := by constructor <;> linarith [hθ.1,hθ.2]
  have hc := cos_pos_of_mem_Ioo hθ'
  have he : circleMap 0 1 θ = ↑(2*cos (θ/2)^2-1:ℝ) + ↑(2*sin (θ/2)*cos (θ/2))*Complex.I := by
    rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← cos_two_mul, ← sin_two_mul,
      mul_div_cancel₀ θ (by norm_num : (2:ℝ) ≠ 0)]
  have hn : 1+circleMap 0 1 θ ≠ 0 := by
    intro hz
    have hh := congrArg Complex.re hz
    simp only [he, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.zero_re, mul_zero, zero_mul] at hh
    nlinarith
  refine ⟨hn, ?_⟩
  rw [cayley, div_eq_iff hn, he, tan_eq_sin_div_cos]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, mul_one, one_mul, sub_zero,
      add_zero, zero_add] <;> field_simp
  · ring
  · rw [sin_sq]; ring

/-- Analytic finite-lead amplitude, including its uniform modulus bounds. -/
structure BoundedAmplitude (A : ℂ → ℂ) : Prop where
  analytic : ∀ z : ℂ, 0 ≤ z.im → AnalyticAt ℂ A z
  lower : ∀ z : ℂ, 0 ≤ z.im → 1 ≤ ‖A z‖
  upper : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖A z‖ ≤ C
  even : ∀ k : ℝ, ‖A (↑(-k))‖ = ‖A k‖

namespace BoundedAmplitude
variable {A : ℂ → ℂ} (h : BoundedAmplitude A)
include h

private def radial (A : ℂ → ℂ) (σ : ℝ) (z : ℂ) := log ‖A (cayley σ z)‖

private lemma harmonic {σ : ℝ} (hs : 0 < σ) {r : ℝ} (hr : |r| < 1) :
    HarmonicOnNhd (radial A σ) (closedBall 0 |r|) := by
  intro z hz
  have hz' : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt hr
  have him := (cayley_im hs hz').le
  have hn : 0 < ‖A (cayley σ z)‖ := zero_lt_one.trans_le (h.lower _ him)
  exact ((h.analytic _ him).comp (cayley_analytic (cayley_ne hz'))).harmonicAt_log_norm
    (norm_pos_iff.mp hn)

private lemma radial_mean {σ r : ℝ} (hs : 0 < σ) (hr : |r| < 1) :
    (∫ θ in Ioo (-π) π, radial A σ (circleMap 0 r θ)) =
      2*π*log ‖A (Complex.I*σ)‖ := by
  have he := (h.harmonic hs hr).circleAverage_eq
  rw [circleAverage_eq_integral_add (-π), smul_eq_mul, ← div_eq_inv_mul, div_eq_iff (by positivity), mul_comm (radial A σ 0)] at he
  rw [intervalIntegral.integral_comp_add_right (fun x => radial A σ (circleMap 0 r x)),
    zero_add, show 2*π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at he
  simpa [radial, cayley] using he

private def boundary (A : ℂ → ℂ) (σ θ : ℝ) :=
  log ‖A (↑(σ*tan (θ/2)))‖

private lemma boundary_mean {σ : ℝ} (hs : 0 < σ) :
    IntegrableOn (boundary A σ) (Ioo (-π) π) ∧
    (∫ θ in Ioo (-π) π, boundary A σ θ) = 2*π*log ‖A (Complex.I*σ)‖ := by
  let r (n : ℕ) := 1-1/(n+1:ℝ)
  let F (n : ℕ) (θ : ℝ) := radial A σ (circleMap 0 (r n) θ)
  let μ : Measure ℝ := volume.restrict (Ioo (-π) π)
  have hr (n : ℕ) : |r n| < 1 := by
    have hu : 1/(n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    unfold r
    rw [abs_of_nonneg (by linarith)]
    exact sub_lt_self _ (by positivity)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hc : Continuous (F n) :=
      (h.harmonic hs (hr n)).continuousOn.comp_continuous (continuous_circleMap _ _)
        (fun θ => sphere_subset_closedBall (circleMap_mem_sphere' _ _ _))
    exact hc.aestronglyMeasurable
  obtain ⟨C,hC⟩ := h.upper
  have hb : Integrable (fun _ => log C) μ :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hu (z : ℂ) (hz : 0 ≤ z.im) : ‖log ‖A z‖‖ ≤ log C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (h.lower z hz))]
    exact log_le_log (zero_lt_one.trans_le (h.lower z hz)) (hC z hz)
  have hb' (n : ℕ) : ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ log C := by
    refine .of_forall fun θ => hu _ (cayley_im hs ?_).le
    rw [norm_circleMap_zero]
    exact hr n
  have hlim : ∀ᵐ θ ∂μ, Tendsto (fun n => F n θ) atTop (𝓝 (boundary A σ θ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have ht : Tendsto r atTop (𝓝 1) := by
      simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    have hcircle : Tendsto (fun n => circleMap 0 (r n) θ) atTop (𝓝 (circleMap 0 1 θ)) := by
      simp only [circleMap_zero]
      exact ht.ofReal.mul_const _
    obtain ⟨hn,he⟩ := cayley_boundary hθ σ
    have hc := (cayley_analytic (σ := σ) hn).continuousAt.tendsto.comp hcircle
    rw [he] at hc
    have him : 0 ≤ (↑(σ*tan (θ/2)):ℂ).im := le_rfl
    exact ((h.analytic _ him).continuousAt.tendsto.comp hc).norm.log
      (zero_lt_one.trans_le (h.lower _ him)).ne'
  constructor
  · have hm' := aestronglyMeasurable_of_tendsto_ae _ hm hlim
    refine hb.mono' hm' ?_
    exact .of_forall fun θ => hu (↑(σ*tan (θ/2))) le_rfl
  · have he := tendsto_integral_of_dominated_convergence (fun _ => log C) hm hb hb' hlim
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr
      (fun n => (h.radial_mean hs (hr n)).symm))

private lemma half_mean {σ : ℝ} (hs : 0 < σ) :
    IntegrableOn (boundary A σ) (Ioo 0 π) ∧
    (∫ θ in Ioo 0 π, boundary A σ θ) = π*log ‖A (Complex.I*σ)‖ := by
  obtain ⟨hi,he⟩ := h.boundary_mean hs
  have hp := hi.mono_set (Ioo_subset_Ioo_left (neg_nonpos.mpr pi_pos.le))
  have hn := hi.mono_set (Ioo_subset_Ioo_right pi_pos.le)
  refine ⟨hp, ?_⟩
  have hx : (∫ θ in (0:ℝ)..π, boundary A σ θ) = ∫ θ in -π..0, boundary A σ θ := by
    have hh (θ : ℝ) : boundary A σ (-θ) = boundary A σ θ := by
      unfold boundary
      rw [neg_div, tan_neg, mul_neg, h.even]
    simpa only [hh,neg_zero] using
      intervalIntegral.integral_comp_neg (boundary A σ) (a := 0) (b := π)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π ≤ π), ← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_nonpos.mpr pi_pos.le)).mpr hn)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mpr hp), ← hx] at he
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le pi_pos.le]
  linarith

end BoundedAmplitude

private def angle (σ k : ℝ) := 2*arctan (k/σ)

private lemma image_angle {σ : ℝ} (hs : 0 < σ) : angle σ '' Ioi 0 = Ioo 0 π := by
  ext θ
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨mul_pos (by norm_num) (arctan_pos.mpr (div_pos hk hs)),
      by unfold angle; linarith [arctan_lt_pi_div_two (k/σ)]⟩
  · intro hθ
    have h₁ : 0 < θ/2 := by linarith [hθ.1]
    have h₂ : θ/2 < π/2 := by linarith [hθ.2]
    refine ⟨σ*tan (θ/2), mul_pos hs (tan_pos_of_pos_of_lt_pi_div_two h₁ h₂), ?_⟩
    rw [angle, mul_div_cancel_left₀ _ hs.ne', arctan_tan ((neg_lt_zero.mpr pi_div_two_pos).trans h₁) h₂]
    ring

private lemma deriv_angle {σ : ℝ} (hs : 0 < σ) (k : ℝ) :
    HasDerivAt (angle σ) (2*σ/(σ^2+k^2)) k := by
  refine ((((hasDerivAt_id' k).div_const σ).arctan).const_mul 2).congr_deriv ?_
  field_simp

/-- Poisson formula for the transmission probability. It includes the
integrability conclusion required for removing the leads by Fatou. -/
theorem BoundedAmplitude.poisson {A : ℂ → ℂ} (h : BoundedAmplitude A)
    {σ : ℝ} (hs : 0 < σ) {G : ℝ → ℝ} (hg : ∀ k > 0, G k = 1/‖A k‖^2) :
    IntegrableOn (poissonLoss σ G) (Ioi 0) ∧
    (∫ k in Ioi 0, poissonLoss σ G k) = π*σ*log ‖A (Complex.I*σ)‖ := by
  have hi : InjOn (angle σ) (Ioi 0) := by
    intro x _ y _ he
    exact (div_left_inj' hs.ne').mp (arctan_strictMono.injective
      (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he))
  have hd (k : ℝ) (_ : k ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (angle σ) (2*σ/(σ^2+k^2)) (Ioi 0) k :=
    (deriv_angle hs k).hasDerivWithinAt
  obtain ⟨hint,he⟩ := h.half_mean hs
  rw [← image_angle hs, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi] at he
  rw [← image_angle hs, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hi] at hint
  have heq : poissonLoss σ G =ᵐ[volume.restrict (Ioi 0)]
      fun k => σ * (|2*σ/(σ^2+k^2)| • BoundedAmplitude.boundary A σ (angle σ k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hA := zero_lt_one.trans_le (h.lower k (by simp))
    rw [poissonLoss, hg k hk, one_div, log_inv, log_pow, BoundedAmplitude.boundary, angle,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), tan_arctan,
      mul_div_cancel₀ _ hs.ne', abs_of_pos (by positivity), smul_eq_mul]
    norm_num
    ring
  refine ⟨(hint.const_mul σ).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_const_mul, he]
  ring
end HawkingRadiation.Uniform
