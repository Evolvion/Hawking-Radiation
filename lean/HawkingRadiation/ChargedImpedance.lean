import HawkingRadiation.ChargedReplacement

/-! # From the core expansion to the physical numerator -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut ReferenceWave.Inner

variable {e : ℕ → Exterior} {t δ D N : ℕ → ℝ} {k α A b m : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Path
variable (h : Path w δ α A b g)
include h


variable (hN : ∀ n, N n ∈ Ioc (0:ℝ) 2)
include hN

theorem denom_first :
    Tendsto (fun n => (1-(w n).d)/t n) atTop (𝓝 (loss k/A)) := by
  have ht := h.cold
  have hl := (continuous_mul_log.continuousAt.tendsto.comp ht).neg
  simp only [Function.comp_def,zero_mul,neg_zero] at hl
  have hu := ht.const_mul (denomC α k)
  rw [mul_zero] at hu
  have hh : Tendsto (fun n => (1-(w n).d)/t n -
      loss k/(e n).A 1 - drift ((e n).A 1) (shift (e n) (t n) (δ n)) k*
        (-(t n*log (t n)))) atTop (𝓝 0) := by
    refine vanish hu ?_
    filter_upwards [h.late,h.cold.eventually_lt_const h.floor] with n hn hv
    have hp := h.time n
    apply le_of_mul_le_mul_right _ hp
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul]
    have he := denom (w n) (h.profile n) h.positive hn hv.le (hN n)
    rw [one_div,log_inv] at he
    convert he using 1
    · congr 1; field_simp
    · ring
  have hv := (hh.add (h.drift_limit.mul hl)).add ((tendsto_const_nhds (x := loss k)).div h.lapse h.lapse_pos.ne')
  simpa only [Pi.div_apply,mul_zero,add_zero,zero_add,sub_add_cancel] using hv

theorem denom_zero : Tendsto (fun n => (w n).d) atTop (𝓝 1) := by
  have hh := ((h.denom_first hN).mul h.cold).const_sub 1
  rw [mul_zero,sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (h.time n).ne',sub_sub_cancel]

theorem impedance_limit (hn : Tendsto N atTop (𝓝 1)) :
    Tendsto (fun n => ((w n).d-Complex.normSq (w n).target)/t n^2) atTop (𝓝 (2*k^2)) := by
  let c (n : ℕ) := (w n).z.re*(w n).v.re+(w n).z.im*(w n).v.im
  let s (n : ℕ) := static (e n) k (t n)
  let d (n : ℕ) := ((w n).M.re-s n)/t n^2
  have hk := h.positive
  have hu : Tendsto (fun n => 1-(w n).L) atTop (𝓝 0) := by
    have hh := ((((h.cold.const_mul (C*k^2)).const_add (2*C*k)).mul h.cold).add
      ((h.denom_zero hN).const_sub 1).abs)
    rw [mul_zero,sub_self,abs_zero,add_zero] at hh
    refine vanish hh ?_
    filter_upwards [h.late] with n hn'
    have hp := h.time n
    have he := (w n).error (h.profile n) hk (hN n) (by linarith)
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
    have hc : √(1-(w n).L) ≤ 1 :=
      Real.sqrt_le_one.mpr (sub_le_self _ (Complex.normSq_nonneg _))
    have hc' := C_pos
    rw [add_comm]
    apply (abs_sub_le 1 (w n).d (w n).L).trans
    apply add_le_add le_rfl
    linarith only [he,mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*C*k*t n by positivity)]
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh := hu.sqrt
    rw [sqrt_zero] at hh
    exact vanish hh (.of_forall fun n => ((w n).contracts (h.profile n)).cross)
  have hd : ∀ᶠ n in atTop, |d n| ≤ (144*diskBound (1/2)+1152)*k^2 := by
    filter_upwards [h.late] with n h'
    rw [show d n = _ from rfl,abs_div,abs_of_pos (sq_pos_of_pos (h.time n)),
      div_le_iff₀ (sq_pos_of_pos (h.time n))]
    exact (w n).static_error (h.profile n) hk (by linarith)
  have hr : Tendsto (fun n => (w n).M.re+s n) atTop (𝓝 0) := by
    have hh := h.cold.const_mul (C*k+144*k)
    rw [mul_zero] at hh
    refine vanish hh ?_
    filter_upwards [h.late] with n h'
    exact (abs_add_le ..).trans ((add_le_add
      ((w n).impedance (h.profile n) hk (by linarith)).2
      ((h.profile n).static_bound hk)).trans_eq (by ring))
  have hm : Tendsto (fun n => (w n).M.im/t n) atTop (𝓝 0) := by
    have hh := (h.cold.mul hn).const_mul ((k*12)^2)
    rw [zero_mul,mul_zero] at hh
    apply hh.congr'
    filter_upwards with n
    have ht := h.time n
    rw [(w n).imag (h.profile n)]
    field_simp
  have hv : ∀ᶠ n in atTop, |Complex.normSq (w n).v| ≤ 1 := by
    filter_upwards with n
    rw [abs_of_nonneg (Complex.normSq_nonneg _)]
    exact ((w n).contracts (h.profile n)).rows.2
  have hz := (small_product hd hr).add (hm.pow 2)
  norm_num at hz
  have hh := (((small_product hd hc).const_mul 2).add
    (small_product hv hz)).add (hn.const_mul (2*k^2))
  rw [mul_zero,zero_add,zero_add,mul_one] at hh
  apply hh.congr'
  filter_upwards with n
  have ht := h.time n
  have he : Complex.normSq (w n).target - (w n).L =
      2*s n*c n + s n^2*Complex.normSq (w n).v := by
    simp only [AtCut.target,AtCut.L,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,s,c]
    ring
  have hu' := (w n).expansion (h.profile n)
  rw [Complex.normSq_apply (w n).M] at hu'
  unfold d
  field_simp
  unfold c at *
  linarith only [he,hu']

theorem denominator_limit (hn : Tendsto N atTop (𝓝 1)) :
    Tendsto (fun n => (1-(w n).d - t n*(loss k/(e n).A 1) -
      drift ((e n).A 1) (shift (e n) (t n) (δ n)) k*t n^2*log (1/t n))/t n^2) atTop
      (𝓝 (denominatorPart A b g k)) := by
  apply ((h.edge_limit.add h.integral_limit).sub (h.impedance_limit hN hn)).congr'
  filter_upwards with n
  have ht := h.time n
  rw [((w n).identity (h.profile n)).2]
  field_simp
  ring

theorem power_limit
    (hw : Tendsto (fun n => (N n-1)/t n) atTop (𝓝 (m*(π*k))))
    :
    Tendsto (fun n => (D n-N n - t n*(loss k/(e n).A 1) -
      drift ((e n).A 1) (shift (e n) (t n) (δ n)) k*t n^2*log (1/t n))/t n^2) atTop
      (𝓝 (finitePart m A b g k)) := by
  have hn : Tendsto N atTop (𝓝 1) := by
    have hh := ((hw.mul h.cold).add_const 1)
    rw [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h.time n).ne',sub_add_cancel]
  have hD : Tendsto D atTop (𝓝 1) := by
    have hh := hn.div (h.denom_zero hN) one_ne_zero
    rw [div_one] at hh
    exact hh.congr' (.of_forall fun n => ((w n).formula (h.profile n) h.positive).symm)
  have hd : Tendsto (fun n => (D n-N n)/t n) atTop (𝓝 (loss k/A)) := by
    have he := hD.mul (h.denom_first hN)
    rw [one_mul] at he
    exact he.congr' (.of_forall fun n => ((w n).difference (h.profile n) h.positive (hN n)).symm)
  have hh := (h.denominator_limit hN hn).add ((hw.add hd).mul (hd.div hD one_ne_zero))
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards with n
  have ht := h.time n
  have hp := ((w n).power (h.profile n) h.positive (hN n)).1
  have hu := (w n).difference (h.profile n) h.positive (hN n)
  rw [Pi.div_apply]
  field_simp at hu ⊢
  linear_combination -hu

end Path

end HawkingRadiation.Charged
