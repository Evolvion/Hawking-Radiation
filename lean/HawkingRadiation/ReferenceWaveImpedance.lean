import HawkingRadiation.ReferenceWaveInnerFinite

/-! # The finite denominator correction

Subtract the static row from the exact impedance row. The real
error is multiplied by a vanishing cross term. The imaginary part
of the impedance survives through the Wronskian term alone.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

def denominatorPart (A b : ℝ) (g : ℝ → ℝ) (k : ℝ) :=
  edgePart g k + integralPart A b k - 2*k^2

def finitePart (m A b : ℝ) (g : ℝ → ℝ) (k : ℝ) :=
  denominatorPart A b g k + (m*(π*k)+loss k/A)*(loss k/A)

variable {e : ℕ → Exterior} {t δ μ D N : ℕ → ℝ} {k α A b m : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, AtCut (e n) (t n) k (D n) (N n)}

theorem small_product {u v : ℕ → ℝ} {K : ℝ} (h : ∀ᶠ n in atTop, |u n| ≤ K)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => u n*v n) atTop (𝓝 0) := by
  have hh := hv.abs.const_mul K
  rw [abs_zero,mul_zero] at hh
  refine vanish hh ?_
  filter_upwards [h] with n hn
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hn (abs_nonneg _)

namespace Track
variable (h : Track w δ μ α A b g)
include h

theorem impedance_limit (hn : Tendsto N atTop (𝓝 1)) :
    Tendsto (fun n => ((w n).d-Complex.normSq (w n).target)/t n^2) atTop (𝓝 (2*k^2)) := by
  let c (n : ℕ) := (w n).z.re*(w n).v.re+(w n).z.im*(w n).v.im
  let s (n : ℕ) := static (e n) k (t n)
  let d (n : ℕ) := ((w n).M.re-s n)/t n^2
  have hk := h.positive
  have hi : Tendsto (fun n => (1-(w n).L)/t n) atTop (𝓝 (loss k/A)) :=
    incoming_limit h.profile (fun n => (w n).incoming) hk h.cold h.lapse h.lapse_pos
  have hu : Tendsto (fun n => 1-(w n).L) atTop (𝓝 0) := by
    have hh := hi.mul h.cold
    rw [mul_zero] at hh
    exact hh.congr' (.of_forall fun n => div_mul_cancel₀ _ (h.time n).ne')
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
  apply ((h.edge_limit.add h.integral_limit).sub (h.impedance_limit hn)).congr'
  filter_upwards with n
  have ht := h.time n
  rw [((w n).identity (h.profile n)).2]
  field_simp
  ring

theorem power_limit (hN : ∀ n, N n ∈ Ioc (0:ℝ) 2)
    (hw : Tendsto (fun n => (N n-1)/t n) atTop (𝓝 (m*(π*k))))
    (hd : Tendsto (fun n => (D n-N n)/t n) atTop (𝓝 (loss k/A))) :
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
    have hh := (hd.mul h.cold).add hn
    rw [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h.time n).ne',sub_add_cancel]
  have hh := (h.denominator_limit hn).add ((hw.add hd).mul (hd.div hD one_ne_zero))
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards with n
  have ht := h.time n
  have hp := ((w n).power (h.profile n) h.positive (hN n)).1
  have hu := (w n).difference (h.profile n) h.positive (hN n)
  rw [Pi.div_apply]
  field_simp at hu ⊢
  linear_combination -hu

end Track
end HawkingRadiation.ReferenceWave.Inner
