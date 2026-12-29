import HawkingRadiation.ChargedWall

/-! # The scaled charged profile of the collapsing wall -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

structure Sequence {e : ℕ → Exterior} {t D N : ℕ → ℝ} {k : ℝ}
    (w : ∀ n, Probe (e n) (t n) k (D n) (N n)) (τ : ℕ → ℝ) : Prop where
  cut : ∀ n, Cut (w n) (τ n)
  cold : Tendsto t atTop (𝓝 0)

variable {e : ℕ → Exterior} {t τ D N : ℕ → ℝ} {k x y r : ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Sequence
variable (h : Sequence w τ)
include h

theorem positive : 0 < k := (h.cut 0).freq

theorem time (n : ℕ) : 0 < t n := (h.cut n).time

theorem shrinking : Tendsto (fun n => t n*12) atTop (𝓝 0) := by
  simpa only [zero_mul] using h.cold.mul_const 12

theorem limit : Tendsto τ atTop (𝓝 0) := by
  have hh := h.cold.const_mul (4*π)
  rw [mul_zero] at hh
  exact hh.congr' (.of_forall fun n => (h.cut n).scale.symm)

theorem M : Tendsto (fun n => mass (τ n)) atTop (𝓝 2) := by
  simpa only [sub_zero,mass] using h.limit.const_sub 2

theorem speed_eq (n : ℕ) (x : ℝ) :
    thermal (e n) (t n) (t n*x) = Layer.RN (τ n) x := by
  rw [thermal,(h.cut n).metric,mul_div_cancel_left₀ _ (h.time n).ne']

theorem radius (n : ℕ) (hx : 12 ≤ x) : t n < t n*x :=
  (h.cut n).wall.trans_le (mul_le_mul_of_nonneg_left hx (h.time n).le)

theorem floor (n : ℕ) (hx : 12 ≤ x) : 1/2 ≤ Layer.RN (τ n) x := by
  rw [← h.speed_eq n]
  exact (h.cut n).half (mul_le_mul_of_nonneg_left hx (h.time n).le)

theorem metric (x : ℝ) :
    Tendsto (fun n => Layer.RN (τ n) x) atTop (𝓝 (Layer.RN 0 x)) :=
  (((h.limit.const_sub 1).div_const x).const_sub 1).const_mul (1-1/x)

theorem limit_floor (hx : 12 ≤ x) : 0 < Layer.RN 0 x :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (ge_of_tendsto (h.metric x) (.of_forall fun n => h.floor n hx))

theorem start_field (hx : 12 ≤ x) :
    Tendsto (fun n => (w n).w.u (t n*x)) atTop (𝓝 1) := by
  have hh := ((h.cold.mul_const x).pow 2).const_mul (k^2)
  norm_num at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with n
  rw [Real.dist_eq]
  exact (h.cut n).field (mul_le_mul_of_nonneg_left hx (h.time n).le)

theorem start_velocity (hy : 12 ≤ y) :
    Tendsto (fun n => (w n).w.v (t n*y)/t n) atTop (𝓝 (velocity0 k y)) := by
  let F (n : ℕ) (x : ℝ) := (t n*x)^2*(w n).w.v (t n*x)/t n^3
  let G (n : ℕ) (x : ℝ) := -(k*x^2*(w n).w.u (t n*x))/Layer.RN (τ n) x
  have hk := h.positive
  have hh : Tendsto (fun n => F n y-F n 12) atTop
      (𝓝 (∫ x in (12:ℝ)..y, -(k*x^2)/Layer.RN 0 x)) := by
    refine derivative_limit (G := G) (M := 2*k*y^2) hy (by positivity) ?_ ?_
    · filter_upwards with n
      have ht := h.time n
      have hd (x : ℝ) (hx : x ∈ Icc (12:ℝ) y) :
          HasDerivAt (fun z => (w n).w.u (t n*z))
            (k*(w n).w.v (t n*x)/thermal (e n) (t n) (t n*x)*t n) x :=
        by simpa only [mul_one] using! ((w n).w.du (h.radius n hx.1)).comp x ((hasDerivAt_id' x).const_mul (t n))
      constructor
      · intro x hx
        have hx' : 0 < x := by linarith [hx.1]
        have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.floor n hx.1)
        have hc := (hd _ hx).continuousAt
        unfold G
        apply ContinuousAt.continuousWithinAt
        exact ((continuousAt_const.mul (continuousAt_id.pow 2)).mul hc).neg.div
          (show ContinuousAt (Layer.RN (τ n)) x by unfold Layer.RN; fun_prop (disch := positivity)) hg.ne'
      intro x hx
      have hu := h.radius n hx.1
      have hv := h.floor n hx.1
      have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hv
      have hx' : 0 < x := by linarith [hx.1]
      constructor
      · apply ((((w n).w.dflux hu).comp x ((hasDerivAt_id' x).const_mul (t n))).div_const
          (t n^3)).congr_deriv
        unfold G
        rw [h.speed_eq n]
        field_simp
      unfold G
      rw [abs_div,abs_of_pos hg,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < k*x^2)]
      have hh := ((w n).reflect.component_bounds (thermal_speed _ ht)
        (h.cut n).wall (mul_le_mul_of_nonneg_left hx.1 ht.le)).1
      exact (div_le_div₀ (by positivity)
        ((mul_le_of_le_one_right (by positivity) hh).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx'.le hx.2 2) hk.le)) (by norm_num : (0:ℝ)<1/2) hv).trans_eq
            (by ring)
    intro x hx
    have hu := ((h.start_field hx.1).const_mul (k*x^2)).neg.div (h.metric x)
      (h.limit_floor hx.1).ne'
    rw [mul_one] at hu
    exact hu
  apply (hh.div_const (y^2)).congr'
  filter_upwards with n
  have hy' : 0 < y := by linarith
  have ht := h.time n
  unfold F
  rw [(w n).reflect.2,mul_zero,zero_div,sub_zero]
  field_simp

theorem start_variation (hy : 12 ≤ y) :
    Tendsto (fun n => ((w n).w.u (t n*y)-1)/t n^2) atTop (𝓝 (field0 k y)) := by
  let F (n : ℕ) (x : ℝ) := (w n).w.u (t n*x)/t n^2
  let G (n : ℕ) (x : ℝ) := k*((w n).w.v (t n*x)/t n)/Layer.RN (τ n) x
  have hk := h.positive
  have hy' : 0 < y := by linarith
  have hh : Tendsto (fun n => F n y-F n 12) atTop (𝓝 (field0 k y)) := by
    refine derivative_limit (G := G) (M := 8*k^2*y) hy (by positivity) ?_ ?_
    · filter_upwards with n
      have ht := h.time n
      constructor
      · intro x hx
        have hx' : 0 < x := by linarith [hx.1]
        have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.floor n hx.1)
        have hc := ((w n).w.dv (h.radius n hx.1) (mul_pos ht hx')).continuousAt.comp
          (f := fun z => t n*z) (x := x) (by fun_prop)
        apply ContinuousAt.continuousWithinAt
        exact (continuousAt_const.mul (hc.div_const (t n))).div
          (show ContinuousAt (Layer.RN (τ n)) x by unfold Layer.RN; fun_prop (disch := positivity)) hg.ne'
      intro x hx
      have hv := h.floor n hx.1
      have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hv
      constructor
      · apply ((((w n).w.du (h.radius n hx.1)).comp x
          ((hasDerivAt_id' x).const_mul (t n))).div_const (t n^2)).congr_deriv
        unfold G
        rw [h.speed_eq n]
        field_simp
      have hu := (w n).reflect.velocity_bound (thermal_speed _ ht) hk
        (h.cut n).wall (mul_le_mul_of_nonneg_left hx.1 ht.le) (fun _ hz =>
          (by norm_num : (1:ℝ)/4 ≤ 1/2).trans ((h.cut n).half hz.1))
      have he : |(w n).w.v (t n*x)/t n| ≤ 4*k*y := by
        rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
        exact hu.trans (by linarith only [mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 4*k*t n by positivity)])
      unfold G
      rw [abs_div,abs_of_pos hg,abs_mul,abs_of_pos hk]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he hk.le)
        (by norm_num : (0:ℝ)<1/2) hv).trans_eq (by ring)
    intro x hx
    exact ((h.start_velocity hx.1).const_mul k).div (h.metric x)
      (h.limit_floor hx.1).ne'
  apply hh.congr'
  filter_upwards with n
  unfold F
  rw [(w n).reflect.1,sub_div]

end Sequence
end HawkingRadiation.Charged
