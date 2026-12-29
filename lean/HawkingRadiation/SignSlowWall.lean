import HawkingRadiation.SignSlowField
import HawkingRadiation.Scattering

/-! # A lower bound on the physical Wronskian at low frequency -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer WaveCert Real

variable {k r x : ℝ}

theorem exact_potential_tail (hx : scale < x) :
    tail exteriorSpeed x = scale / (2*x^2) := by
  have ht := scale_pos
  have he : exteriorSpeed = schwarzschild scale := by
    funext y
    have hy := schwarzschild_speed (y/scale)
    rw [mul_div_cancel₀ _ ht.ne',one_div_div] at hy
    exact hy
  rw [he]
  let A (y : ℝ) := -scale / (2*y^2)
  have hd {y : ℝ} (hy : scale < y) : HasDerivAt A (Transfer.density (schwarzschild scale) y) y := by
    have hp := ht.trans hy
    refine ((hasDerivAt_const _ (-scale)).fun_div (((hasDerivAt_id' y).fun_pow 2).const_mul 2)
      (by positivity)).congr_deriv ?_
    rw [Transfer.density,Schwarzschild.deriv_speed ht.le hy,
      abs_of_nonneg (by positivity : 0 ≤ scale / y^2)]
    norm_num
    field_simp
  have hz : Tendsto A atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by norm_num : (0:ℝ) < 2))
  rw [tail,integral_Ioi_of_hasDerivAt_of_tendsto
    (hd hx).continuousAt.continuousWithinAt (fun y hy => hd (hx.trans hy))
    ((Schwarzschild.speed ht.le).density_integrable hx) hz]
  unfold A
  ring

/-- At small k, flux alone gives a lower bound proportional to k. The
fixed-z wall, reached from both ends, replaces it by a uniform constant. -/
theorem low_W_lower (hk : 0 < k) (hw : scale*k ≤ 1/10000) : 3/20 ≤ ‖W k‖ := by
  let r := (1/2)/(scale*k)
  have ht := scale_pos
  have hr : 1 < r := (one_lt_div (mul_pos ht hk)).mpr (by linarith)
  have hz : scale*k*r = 1/2 := mul_div_cancel₀ _ (mul_pos ht hk).ne'
  have hx := onExterior hr
  refine ColdSpeed.W_wall ht hk (baseModes 1).speed ((baseModes 1).out hk)
    ((baseModes 1).inc hk) hr hz ?_ (low_field_wall hk hw hz) (onExterior radius_gt)
  rw [exact_potential_tail hx]
  have hp := zero_lt_one.trans hr
  have he : scale / (2*(scale*r)^2) / k = 2*scale*k := by
    field_simp
    nlinarith only [congrArg (fun y : ℝ => y^2) hz]
  rw [he]
  linarith

end HawkingRadiation.Response.Endpoint
