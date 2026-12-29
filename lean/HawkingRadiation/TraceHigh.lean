import HawkingRadiation.TraceHighTrace
import HawkingRadiation.TraceComparison
import HawkingRadiation.ColdWallVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A quadratic bound for the high-frequency logarithmic loss

The absolute speed variation controls the inverse transmission by a
squared hyperbolic cosine. This gives an integrable high-frequency
majorant uniformly over the exterior class.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform

open Transfer

variable {g : ℝ → ℝ} {D : ℝ → ℝ} {k t s : ℝ} {e : Exterior}

/-- Passing the cut to the horizon removes the shear between the reduced
Schrödinger state and the original radial field. -/
theorem PhysicalSpectrum.inverse_cosh_bound (h : PhysicalSpectrum g t D) (hg : Speed g t)
    (ht : 0 < t) (hk : 0 < k) (hu : ∀ r > t, g r ≤ 1-t/r)
    (hs : ∀ r > t, tail g r / k ≤ 2*s) :
    (unscale t D k)⁻¹ ≤ cosh s ^ 2 := by
  obtain ⟨P,Q,ho,hi,R,hR,hD⟩ := h k hk
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
  have hc := (((((hr.const_mul k).add
    ((tendsto_const_nhds.div hr ht.ne' (a := t)).const_sub 1)).pow 2).mul_const
      (exp (2*s) + exp (-(2*s)))).add_const (2*k^2*t^2))
  rw [div_self ht.ne',sub_self,add_zero] at hc
  have hb : (D k)⁻¹ ≤ (k*t)^2*(exp (2*s)+exp (-(2*s))) + 2*k^2*t^2 := by
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with r hx
    rw [hD,P.D_wall_independent Q ht hk hR hx]
    exact HighFrequency.inverse_at_radius ho hi hg ht hk hx (hu _ hx) (hs _ hx)
  rw [unscale,mul_inv,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  refine hb.trans_eq ?_
  rw [show -(2*s) = 2*(-s) by ring,two_mul,two_mul,exp_add,exp_add,Real.cosh_eq]
  have he : exp s * exp (-s) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linear_combination -2*k^2*t^2*he

/-- The sharp speed-variation estimate at a thermal radius, combined
with the mass envelope, is uniform all the way to the horizon. -/
theorem HighFrequency.tail_uniform (e : Exterior) (ht : 0 < t) {r : ℝ} (hr : t < r) :
    tail (thermal e t) r ≤ 1.2/t := by
  have hp := ht.trans hr
  have he := (le_sub_iff_add_le.mp (thermal_envelope e ht r hr))
  refine (ColdWall.tail_cap e ht hr).trans ?_
  rw [div_le_div_iff₀ hp ht]
  have hh : thermal e t r * r ≤ r-t := by
    have hu := mul_le_mul_of_nonneg_right he hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hu
    linarith
  have hm := mul_le_mul_of_nonneg_left hr.le ((thermal_speed e ht).pos hr).le
  unfold ColdWall.cap
  linarith only [hh,hm,hr,mul_nonneg (sq_nonneg (thermal e t r)) ht.le]

/-- The bound is valid for every positive frequency. -/
theorem inverse_probability_cosh (hk : 0 < k) :
    (probability₀ e k)⁻¹ ≤ cosh ((3/5)/(horizonScale e*k)) ^ 2 := by
  have ht := horizonScale_pos e
  refine (exteriorSpectrum_physical e).inverse_cosh_bound (thermal_speed e ht) ht hk
    (thermal_envelope e ht) ?_
  intro r hr
  refine (div_le_div_of_nonneg_right (HighFrequency.tail_uniform e ht hr) hk.le).trans_eq ?_
  ring

theorem HighFrequency.of_inverse (hk : 0 < k)
    (hs : (probability₀ e k)⁻¹ ≤ cosh s ^ 2) : -log (probability₀ e k) ≤ s^2 := by
  have he : (probability₀ e k)⁻¹ ≤ exp (s^2/2)^2 :=
    hs.trans (pow_le_pow_left₀ (cosh_pos s).le (cosh_le_exp_half_sq s) 2)
  rw [← Real.log_inv]
  refine (Real.log_le_log (inv_pos.mpr (probability₀_mem e hk).1) he).trans_eq ?_
  rw [Real.log_pow,Real.log_exp]
  push_cast
  ring

theorem quadratic_log_bound (hk : 0 < k) :
    -log (probability₀ e k) ≤ (9/25)/(horizonScale e*k)^2 := by
  refine (HighFrequency.of_inverse hk (inverse_probability_cosh hk)).trans_eq ?_
  ring

theorem high_log_bound (hk : 0 < k) (_hw : 1 ≤ horizonScale e * k) :
    -log (probability₀ e k) ≤ (9/25)/(horizonScale e*k)^2 :=
  quadratic_log_bound hk

/-- For monotone speed, integration by parts removes the absolute value
from the variation and the geometric trace bounds the answer. -/
theorem HighFrequency.monotone_tail (hm : MonotoneOn e.g (Ioi 1)) {r : ℝ}
    (hr : horizonScale e < r) :
    tail (thermal e (horizonScale e)) r ≤ ((2+e.τ)/6) / horizonScale e := by
  let t := horizonScale e
  let g := thermal e t
  have ht : 0 < t := horizonScale_pos e
  have hg : Speed g t := thermal_speed e ht
  have hmono : MonotoneOn g (Ioi t) := fun _ hx _ hy h =>
    hm ((one_lt_div ht).mpr hx) ((one_lt_div ht).mpr hy) (div_le_div_of_nonneg_right h ht.le)
  have hd (x : ℝ) (hx : t < x) :
      HasDerivAt (fun y => g y/y) (density g x - Trace.density e x) x := by
    have hp := ht.trans hx
    have hn : 0 ≤ deriv g x := by
      rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
      exact hmono.derivWithin_nonneg
    refine ((hg.diff hx).hasDerivAt.fun_div (hasDerivAt_id' x) hp.ne').congr_deriv ?_
    change _ = |deriv g x|/x - g x/x^2
    rw [abs_of_nonneg hn]
    field_simp
  have hz : Tendsto (fun x => g x/x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop t] with x hx using
        div_nonneg (hg.pos hx).le (ht.trans hx).le
    filter_upwards [eventually_gt_atTop t] with x hx using
      div_le_div_of_nonneg_right (hg.le hx) (ht.trans hx).le
  have h₁ := hg.density_integrable hr
  have h₂ := (Trace.density_integrable e).mono_set (Ioi_subset_Ioi hr.le)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (f' := fun x => density g x - Trace.density e x)
    (hd r hr).continuousAt.continuousWithinAt (fun x hx => hd x (hr.trans hx))
    (h₁.sub h₂) hz
  rw [integral_sub h₁ h₂] at he
  have hh : tail g r ≤ ∫ x in Ioi r, Trace.density e x := by
    unfold tail
    exact sub_nonpos.mp (he.trans_le (sub_nonpos.mpr (div_nonneg (hg.pos hr).le (ht.trans hr).le)))
  have hp : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi t)] Trace.density e := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
      div_nonneg (hg.pos hx).le (sq_nonneg _)
  have hu := setIntegral_mono_set (Trace.density_integrable e) hp
    (ae_of_all _ (fun _ hx => hr.trans hx))
  rw [Trace.density_integral] at hu
  exact hh.trans (hu.trans (div_le_div_of_nonneg_right (integrated_speed e) ht.le))

theorem monotone_log_bound (hm : MonotoneOn e.g (Ioi 1)) (hk : 0 < k) :
    -log (probability₀ e k) ≤ ((2+e.τ)/12)^2/(horizonScale e*k)^2 := by
  have ht := horizonScale_pos e
  rw [← div_pow]
  refine HighFrequency.of_inverse hk ((exteriorSpectrum_physical e).inverse_cosh_bound
    (thermal_speed e ht) ht hk (thermal_envelope e ht) ?_)
  intro r hr
  refine (div_le_div_of_nonneg_right (HighFrequency.monotone_tail hm hr) hk.le).trans_eq ?_
  ring

theorem charged_log_bound {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (hk : 0 < k) :
    -log (probability₀ (Charged.exterior τ) k) ≤
      ((2+τ)/12)^2/(horizonScale (Charged.exterior τ)*k)^2 := by
  have hm : MonotoneOn (Charged.exterior τ).g (Ioi 1) := by
    rw [Charged.exterior_eq hτ]
    intro x hx y hy hxy
    change 1 < x at hx
    change 1 < y at hy
    have hx' := zero_lt_one.trans hx
    have hy' := zero_lt_one.trans hy
    change 1 * Layer.RN τ x ≤ 1 * Layer.RN τ y
    rw [one_mul,one_mul,Layer.RN,Layer.RN]
    have hn := sub_nonneg.mpr hτ.2
    exact mul_le_mul
      (sub_le_sub_left (one_div_le_one_div_of_le hx' hxy) _)
      (sub_le_sub_left (div_le_div_of_nonneg_left hn hx' hxy) _)
      (sub_nonneg.mpr ((div_le_one hx').mpr (by linarith [hτ.1])))
      (sub_nonneg.mpr ((div_le_one hy').mpr hy.le))
  simpa only [Charged.temperature hτ] using monotone_log_bound hm hk

theorem charged_high_log_bound {τ : ℝ} (hτ : τ ∈ Ioc (0:ℝ) 1) (hk : 0 < k) :
    -log (probability₀ (Charged.exterior τ) k) ≤
      (1/16)/(horizonScale (Charged.exterior τ)*k)^2 := by
  refine (charged_log_bound hτ hk).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  have hp := hτ.1
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ (2+τ)/12)
    (by linarith [hτ.2] : (2+τ)/12 ≤ 1/4) 2).trans (by norm_num)

end HawkingRadiation.Uniform
