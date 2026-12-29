import HawkingRadiation.ColdWallBarrier

/-! # Sharp variation of the exterior radial speed -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer

def surplus (g : ℝ → ℝ) (r : ℝ) := reward (g r) (g (1.5*r))/r^2

def barrier (e : Exterior) (t r : ℝ) := -ψ (e.A (r/t)) (e.g (r/t))/r
def bill (e : Exterior) (t r : ℝ) :=
  (ψ (e.A (r/t)) (e.g (r/t))-(speedRate e (r/t)-0.8*e.A (r/t)*J e (r/t)))/r^2

variable (e : Exterior) {r t R : ℝ}

theorem scaled_speed (ht : 0 < t) (hr : t < r) :
    HasDerivAt (thermal e t) (speedRate e (r/t)/r) r := by
  refine ((speed_deriv e ((one_lt_div ht).mpr hr)).comp r
    ((hasDerivAt_id' r).div_const t)).congr_deriv ?_
  have hp := ht.trans hr
  field_simp

theorem dbarrier (ht : 0 < t) (hr : t < r) :
    HasDerivAt (barrier e t) (bill e t r) r := by
  have hp := ht.trans hr
  have h₀ : 1 < r/t := (one_lt_div ht).mpr hr
  have ha : HasDerivAt (fun x => e.A (x/t)) (lapseRate e (r/t)/r) r := by
    refine ((e.dA h₀).comp r ((hasDerivAt_id' r).div_const t)).congr_deriv ?_
    unfold lapseRate Exterior.U
    field_simp
  have he := (((ha.const_mul 0.8).const_sub 1).fun_mul (scaled_speed e ht hr)).const_add 1.2
  refine (he.neg.fun_div (hasDerivAt_id' r) hp.ne').congr_deriv ?_
  simp only [Pi.neg_apply,bill,ψ,thermal,speedRate,Exterior.g]
  field_simp
  ring

theorem bill_lower (ht : 0 < t) (hr : t < r) :
    surplus (thermal e t) r + density (thermal e t) r ≤ bill e t r := by
  have hp := ht.trans hr
  rw [density,(scaled_speed e ht hr).deriv,abs_div,abs_of_pos hp]
  unfold bill surplus thermal
  rw [mul_div_assoc (1.5:ℝ)]
  have he := retained e ((one_lt_div ht).mpr hr)
  field_simp
  convert he using 1
  ring_nf

theorem surplus_nonneg (ht : 0 < t) (hr : t < r) :
    0 ≤ surplus (thermal e t) r := by
  have hg := thermal_speed e ht
  exact div_nonneg (reward_nonneg (hg.pos hr).le (hg.pos (show t < 1.5*r by linarith)).le)
    (sq_nonneg _)

theorem bill_nonneg (ht : 0 < t) (hr : t < r) : 0 ≤ bill e t r :=
  (add_nonneg (surplus_nonneg e ht hr)
    (div_nonneg (abs_nonneg _) (ht.trans hr).le)).trans (bill_lower e ht hr)

theorem barrier_zero (ht : 0 < t) : Tendsto (barrier e t) atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl := hi.const_mul (-1.5125)
  rw [mul_zero] at hl
  have hg := thermal_speed e ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop t] with r hr
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (neg_le_neg ((ψ_cap (hg.pos hr).le
      (g_le_A e ((one_lt_div ht).mpr hr))).trans (cap_upper _))) (ht.trans hr).le
  · filter_upwards [eventually_gt_atTop t] with r hr
    have hu := e.lapse_le_one ((one_lt_div ht).mpr hr).le
    have hp : 0 < e.g (r/t) := hg.pos hr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [ψ_lower hp.le hu]) (ht.trans hr).le

theorem bill_int (ht : 0 < t) (hR : t < R) : IntegrableOn (bill e t) (Ioi R) :=
  integrableOn_Ioi_deriv_of_nonneg (dbarrier e ht hR).continuousAt.continuousWithinAt
    (fun _ hx => dbarrier e ht (hR.trans hx)) (fun _ hx => bill_nonneg e ht (hR.trans hx))
    (barrier_zero e ht)

theorem surplus_int (ht : 0 < t) (hR : t < R) :
    IntegrableOn (surplus (thermal e t)) (Ioi R) := by
  have hg := thermal_speed e ht
  apply Integrable.mono' (bill_int e ht hR)
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    have hx₀ := hR.trans hx
    have hp := ht.trans hx₀
    have h₁ := (hg.diff hx₀).continuousAt
    have h₂ : ContinuousAt (fun r : ℝ => thermal e t (1.5*r)) x :=
      (hg.diff (show t < 1.5*x by linarith)).continuousAt.comp
        (continuousAt_id.const_mul _)
    apply ContinuousAt.continuousWithinAt
    unfold surplus reward
    fun_prop (disch := positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ := hR.trans hr
    rw [Real.norm_eq_abs,abs_of_nonneg (surplus_nonneg e ht hr₀)]
    exact (le_add_of_nonneg_right
      (show 0 ≤ density (thermal e t) r from div_nonneg (abs_nonneg _) (ht.trans hr₀).le)).trans
        (bill_lower e ht hr₀)

theorem variation (ht : 0 < t) (hR : t < R) :
    tail (thermal e t) R + (∫ r in Ioi R, surplus (thermal e t) r) ≤ cap (thermal e t R)/R := by
  have hg := thermal_speed e ht
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    ((dbarrier e ht hR).continuousAt.continuousWithinAt (s := Ici R))
    (fun _ hx => dbarrier e ht (hR.trans hx)) (bill_int e ht hR) (barrier_zero e ht)
  have ho := setIntegral_mono_on ((surplus_int e ht hR).add (hg.density_integrable hR))
    (bill_int e ht hR) measurableSet_Ioi (fun _ hx => bill_lower e ht (hR.trans hx))
  simp only [Pi.add_apply] at ho
  rw [integral_add (surplus_int e ht hR) (hg.density_integrable hR),he,
    barrier,zero_sub,neg_div,neg_neg,add_comm] at ho
  exact ho.trans (div_le_div_of_nonneg_right (ψ_cap (hg.pos hR).le
    (g_le_A e ((one_lt_div ht).mpr hR))) (ht.trans hR).le)

def V (g : ℝ → ℝ) (r : ℝ) := 1.5125/r - ∫ s in Ioi r, surplus g s

theorem V_le (ht : 0 < t) (hR : t < R) : V (thermal e t) R ≤ 1.5125/R :=
  sub_le_self _ (setIntegral_nonneg measurableSet_Ioi (fun _ hx => surplus_nonneg e ht (hR.trans hx)))

theorem tail_cap (ht : 0 < t) (hR : t < R) :
    tail (thermal e t) R ≤ cap (thermal e t R)/R :=
  (le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi
    (fun _ hx => surplus_nonneg e ht (hR.trans hx)))).trans (variation e ht hR)

theorem tail_le_V (ht : 0 < t) (hR : t < R) : tail (thermal e t) R ≤ V (thermal e t) R :=
  le_sub_iff_add_le.mpr ((variation e ht hR).trans (div_le_div_of_nonneg_right (cap_upper _)
    (ht.trans hR).le))

theorem V_step {x y : ℝ} (ht : 0 < t) (hr : t < r) (hR : r ≤ R)
    (hx : ∀ s ∈ Icc r R, x ≤ thermal e t s)
    (hy : ∀ s ∈ Icc r R, y ≤ thermal e t (1.5*s)) :
    V (thermal e t) r ≤ V (thermal e t) R + (1.5125-reward x y)*(1/r-1/R) := by
  have hp := ht.trans hr
  have hc : ContinuousOn (fun s : ℝ => reward x y/s^2) (Icc r R) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun _ hs => pow_ne_zero _
      (hp.trans_le hs.1).ne')
  have hi : IntervalIntegrable (fun s : ℝ => reward x y/s^2) volume r R :=
    hc.intervalIntegrable_of_Icc hR
  have hd : ∀ s ∈ uIcc r R, HasDerivAt (fun z => -(reward x y)/z) (reward x y/s^2) s := by
    intro s hs
    rw [uIcc_of_le hR] at hs
    refine ((hasDerivAt_const s (-(reward x y))).fun_div
      (hasDerivAt_id' s) (hp.trans_le hs.1).ne').congr_deriv ?_
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hj := surplus_int e ht hr
  have ho := intervalIntegral.integral_mono_on hR hi
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR |>.mpr
      (hj.mono_set Ioc_subset_Ioi_self)) (fun s hs =>
        div_le_div_of_nonneg_right (reward_mono (hx s hs) (hy s hs)) (sq_nonneg _))
  rw [he,← intervalIntegral.integral_Ioi_sub_Ioi hj hR] at ho
  unfold V
  simp only [div_eq_mul_inv] at ho ⊢
  linarith only [ho]

end HawkingRadiation.Uniform.ColdWall
