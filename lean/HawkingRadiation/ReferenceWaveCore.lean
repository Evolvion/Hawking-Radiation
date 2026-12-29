import HawkingRadiation.ReferenceWaveRotation

/-! # The finite profile at the entrance to the charged core -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

def radial0 (A y : ℝ) := 1 + 1/A/y

def density0 (A b k y : ℝ) :=
  4*(radial0 A y)^3*(k*y+k*b)^2/y^2/A - 4*k^2/A

def integralPart (A b k : ℝ) :=
  regular (density1 A b k) (density0 A b k) (1/A) (4*k^2/A) (drift A b k)

variable {e : ℕ → Exterior} {t δ μ D N : ℕ → ℝ} {k α A b r s y : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, AtCut (e n) (t n) k (D n) (N n)}

theorem small_sin (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hy : 0 < y) (hk : 0 < k) :
    Tendsto (fun n => sin (k*(t n*y))/t n) atTop (𝓝 (k*y)) := by
  have hh := ht.const_mul (k^2*y^2)
  rw [mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with n
  have h := hp n
  rw [Real.dist_eq,show sin (k*(t n*y))/t n-k*y = (sin (k*(t n*y))-k*(t n*y))/t n
    by field_simp,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact (Outer.sin_linear (by positivity)).trans_eq (by ring)

namespace Track
variable (h : Track w δ μ α A b g)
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
  rw [Pi.div_apply,AtCut.dissipation,leading]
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
      atTop (𝓝 (density0 A b k y)) := by
  have hy' := (one_div_pos.mpr h.lapse_pos).trans hy
  have hh := (((((h.start_radius hy).pow 3).const_mul 4).mul ((h.start_phase hy).pow 2)).mul
    (h.weight_start hy')).div h.lapse h.lapse_pos.ne'
  rw [mul_one_div] at hh
  apply (hh.sub (h.leading_start hy')).congr'
  filter_upwards with n
  have ht := h.time n
  rw [Pi.div_apply,AtCut.dissipation]
  field_simp

end Track
end HawkingRadiation.ReferenceWave.Inner
