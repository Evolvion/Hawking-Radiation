import HawkingRadiation.ChargedRotation

/-! # Convergence of the regularized core integral -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut ReferenceWave.Inner

variable {e : ℕ → Exterior} {t δ D N : ℕ → ℝ} {k α A b r s y : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Path
variable (h : Path w δ α A b g)
include h

theorem fixed_density (hs : 0 < s) :
    Tendsto (fun n => ((w n).dissipation (δ n) s-leading ((e n).A 1) k s)/t n) atTop
      (𝓝 (density1 A b k s)) := by
  have hr := h.fixed_radius_one s
  have hu := (h.fixed_radius s).mul (((hr.pow 2).add hr).add_const 1)
  rw [show (1:ℝ)^2+1+1=3 by norm_num] at hu
  have hv := h.phase_zero hs
  have hh := ((((hu.mul (hv.pow 2)).add
    ((h.rotation_limit hs).mul (hv.add_const (sin (k*s))))).const_mul 4).mul_const (W s)).div
      h.lapse h.lapse_pos.ne'
  apply hh.congr'
  filter_upwards with n
  have hp := h.time n
  have ha := (e n).A_pos (r := 1) le_rfl
  rw [Pi.div_apply,ReferenceWave.AtCut.dissipation,leading]
  field_simp
  ring

theorem weight_start (hy : 0 < y) :
    Tendsto (fun n => t n^2*W (t n*y)) atTop (𝓝 (1/y^2)) := by
  have hu := (h.cold.mul_const y).const_mul (12*π)
  rw [zero_mul,mul_zero] at hu
  have hv : Tendsto (fun n => (t n*y)^2*W (t n*y)) atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hu (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards with n
    rw [Real.dist_eq]
    exact (W_scaled (mul_pos (h.time n) hy)).2.2
  apply (hv.div_const (y^2)).congr'
  filter_upwards with n
  field_simp

theorem leading_start (hy : 0 < y) :
    Tendsto (fun n => leading ((e n).A 1) k (t n*y)) atTop (𝓝 (4*k^2/A)) := by
  have hh := ((((small_sin h.cold h.time hy h.positive).pow 2).const_mul 4).mul
    (h.weight_start hy)).div h.lapse h.lapse_pos.ne'
  rw [show 4*(k*y)^2*(1/y^2) = 4*k^2 by field_simp] at hh
  apply hh.congr'
  filter_upwards with n
  have hp := h.time n
  rw [Pi.div_apply,leading]
  field_simp

theorem start_region (hy : 1/A < y) :
    ∀ᶠ n in atTop, start (δ n) ≤ t n*y := by
  filter_upwards [h.startAt.eventually_lt_const hy] with n hn
  exact ((div_lt_iff₀' (h.time n)).mp hn).le

theorem start_radius (hy : 1/A < y) :
    Tendsto (fun n => rad (δ n) (t n*y)) atTop (𝓝 (radial0 A y)) := by
  have ha := h.floor
  have hy' := (one_div_pos.mpr h.lapse_pos).trans hy
  have hu := h.cold.const_mul (4*π*(1/α))
  rw [mul_zero] at hu
  have hv : Tendsto (fun n => rad (δ n) (t n*y)-1-1/(e n).A 1/y) atTop (𝓝 0) := by
    refine vanish hu ?_
    filter_upwards [h.start_region hy] with n hn
    have hp := h.time n
    have hh := (radius (h.profile n) hn).2
    rw [show t n/(t n*y) = 1/y by field_simp,mul_one_div] at hh
    exact hh.trans_eq (by field_simp)
  have hh := ((hv.add (((tendsto_const_nhds (x := (1:ℝ))).div h.lapse h.lapse_pos.ne').div_const y))).const_add 1
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [Pi.div_apply,sub_add_cancel,add_sub_cancel]

theorem start_phase (hy : 1/A < y) :
    Tendsto (fun n => (w n).B (rad (δ n) (t n*y))/t n) atTop (𝓝 (k*y+k*b)) := by
  have hy' := (one_div_pos.mpr h.lapse_pos).trans hy
  have hu := h.cold.const_mul (phaseC α*k^2*y)
  rw [mul_zero] at hu
  have hv : Tendsto (fun n => ((w n).B (rad (δ n) (t n*y))-sin (k*(t n*y))-
      k*t n*shift (e n) (t n) (δ n))/t n) atTop (𝓝 0) := by
    refine vanish hu ?_
    filter_upwards [h.start_region hy,h.late] with n hn hc
    rw [abs_div,abs_of_pos (h.time n),div_le_iff₀ (h.time n)]
    exact ((w n).shifted_phase (h.profile n) h.positive hc hn).trans_eq (by ring)
  have hh := hv.add ((small_sin h.cold h.time hy' h.positive).add (h.offset.const_mul k))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  have ht := h.time n
  field_simp
  ring

theorem start_density (hy : 1/A < y) :
    Tendsto (fun n => (w n).dissipation (δ n) (t n*y)-leading ((e n).A 1) k (t n*y))
      atTop (𝓝 (Inner.density0 A b k y)) := by
  have hy' := (one_div_pos.mpr h.lapse_pos).trans hy
  have hh := (((((h.start_radius hy).pow 3).const_mul 4).mul ((h.start_phase hy).pow 2)).mul
    (h.weight_start hy')).div h.lapse h.lapse_pos.ne'
  rw [mul_one_div] at hh
  apply (hh.sub (h.leading_start hy')).congr'
  filter_upwards with n
  have ht := h.time n
  rw [Pi.div_apply,ReferenceWave.AtCut.dissipation]
  field_simp

end Path
namespace Path
variable (h : Path w δ α A b g)
include h

theorem drift_limit :
    Tendsto (fun n => drift ((e n).A 1) (shift (e n) (t n) (δ n)) k) atTop
      (𝓝 (drift A b k)) := by
  have ha := h.lapse_pos
  exact (((tendsto_const_nhds.div (h.lapse.pow 2) (by positivity)).add
    ((tendsto_const_nhds.div h.lapse ha.ne').mul h.offset)).const_mul 2).mul_const _

theorem integral_limit :
    Tendsto (fun n => ((∫ s in Ioi (start (δ n)), (w n).dissipation (δ n) s) -
      loss k/(e n).A 1 - drift ((e n).A 1) (shift (e n) (t n) (δ n)) k*t n*log (1/t n))
        /t n) atTop (𝓝 (Inner.integralPart A b k)) := by
  have hk := h.positive
  have ha := h.floor
  have hl := ge_of_tendsto h.startAt (.of_forall fun n => show 1/2 ≤ start (δ n)/t n from
    (le_div_iff₀ (h.time n)).mpr (by linarith [(h.profile n).start_mem.1]))
  have h₁ : 0 ≤ c₁ α k := by unfold c₁ slow phaseC coreC middleC; positivity
  have h₂ : 0 ≤ c₂ α k := by unfold c₂ fast phaseC coreC middleC; positivity
  simp_rw [← leading_integral]
  refine regular_limit (v := fun n => leading ((e n).A 1) k) (J := 20*k^2/α)
    (K := 2*c₂ α k) (M := c₁ α k) (L := farC α k)
    h.cold h.startAt h.drift_limit hl h₁ (by positivity) (by positivity) ?_
    (fun _ hx => h.leading_start hx) (fun _ hx => h.fixed_density hx) (fun _ hy => h.start_density hy)
  filter_upwards [h.late,h.vanishing_start.eventually_lt_const zero_lt_one] with n hn hv
  have hp := h.time n
  have hA := (e n).A_pos (r := 1) le_rfl
  refine ⟨hp,(h.profile n).start_mem.1,hv.le,?_,((w n).identity (h.profile n)).1,?_,
    leading_integrable hk hA,?_,?_,?_⟩
  · intro x hx
    have hu := (h.profile n).start_pos.trans_le hx.1
    have hr := ((h.profile n).drad hx.1).continuousAt
    have hb := ((w n).coreB (h.profile n) hx.1).continuousAt
    exact ((((continuousAt_const.mul (hr.pow 3)).mul (hb.pow 2)).mul
      (weight_cont hu)).div_const _).continuousWithinAt
  · intro x hx
    have hu : ContinuousAt (fun x => sin (k*x)) x := by fun_prop
    exact (((continuousAt_const.mul (hu.pow 2)).mul (weight_cont hx)).div_const _).continuousWithinAt
  · intro x hx
    exact (leading_bound hk hA hx).trans
      (div_le_div_of_nonneg_left (by positivity) ha (h.profile n).floor)
  · intro x hx
    have hu := near (w n) (h.profile n) hk hn hx.1.le hx.2
    have hx' := (h.profile n).start_pos.trans hx.1
    have hz : t n/x ≤ 2 := (div_le_iff₀ hx').mpr (by linarith [(h.profile n).start_mem.1,hx.1])
    have he : t n/x ≤ 2*√(t n/x) := by
      have hh := sq_sqrt (by positivity : 0 ≤ t n/x)
      nlinarith only [hz,hh,sqrt_nonneg (t n/x)]
    apply hu.trans
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ c₂ α k*(t n/x) by positivity)]
  exact fun _ hx => far (w n) (h.profile n) hk hn (hv.trans hx).le hx.le

end Path

end HawkingRadiation.Charged
