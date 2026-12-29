import HawkingRadiation.AngularGeometry
import HawkingRadiation.DensityKernel
import HawkingRadiation.FirstOrder

/-! # The adjoint row in the harmonic coordinate of a charged core

Use the horizon-unit radius up to the reflecting cut 12. Divide the
second coordinate of the adjoint row by r². In the harmonic time s
its derivative is exactly k times the first coordinate, including
where the charged core meets the intervening region.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open Transfer Throat

structure Profile (e : Exterior) (t α δ μ : ℝ) : Prop extends Angular.Matched e α δ μ where
  scale : e.τ = 4*π*t

variable {e : Exterior} {t α δ μ k r s : ℝ}

def start (δ : ℝ) := log (1+δ)/(4*π)
def rad (δ s : ℝ) := 1 + δ/(exp (4*π*s)-1)

theorem at_start (hδ : 0 < δ) : rad δ (start δ) = 2 := by
  rw [rad,start,mul_div_cancel₀ _ (by positivity : 4*π ≠ 0),exp_log (by positivity),
    add_sub_cancel_left,div_self hδ.ne']
  norm_num

theorem rad_gt (hδ : 0 < δ) (hs : 0 < s) : 1 < rad δ s :=
  lt_add_of_pos_right _ (div_pos hδ (Spectrum.exp_sub_one_pos (by positivity)))

theorem rad_tendsto (hδ : 0 < δ) : Tendsto (rad δ) atTop (𝓝[>] 1) := by
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < 4*π by positivity))
  have hh := ((tendsto_const_nhds (x := δ)).div_atTop
    (he.atTop_add (tendsto_const_nhds (x := (-1:ℝ))))).const_add 1
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,(eventually_gt_atTop 0).mono fun _ hs => rad_gt hδ hs⟩
  simpa only [Function.comp_def, id_eq, ← sub_eq_add_neg,add_zero] using! hh

namespace Profile
variable (h : Profile e t α δ μ)
include h

theorem time : 0 < t := by
  have he := e.temperature.1
  rw [h.scale] at he
  exact pos_of_mul_pos_right he (by positivity)

theorem wall : t < t*12 := lt_mul_of_one_lt_right h.time (by norm_num)

theorem charge_eq : δ * e.A 1 = 4*π*t := h.temperature.symm.trans h.scale

theorem start_mem : start δ ∈ Icc (t/2) (t/α) := by
  have hδ := h.charge.1
  have ha := h.positive
  have hp := e.A_pos (r := 1) le_rfl
  have hx := h.charge_eq
  have hu := mul_le_mul_of_nonneg_left (e.lapse_le_one (r := 1) le_rfl) hδ.le
  unfold start
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [← one_div,le_sub_comm,div_le_iff₀ (by positivity)]
    have hb : 4*π*t ≤ δ := by linarith
    have hc : 1+δ ≤ 2 := by linarith [h.charge.2]
    linarith only [mul_le_mul hb hc (by positivity) hδ.le]
  · rw [div_le_div_iff₀ (by positivity) ha]
    have hl := log_le_sub_one_of_pos (show 0 < 1+δ by positivity)
    exact (mul_le_mul (by linarith : log (1+δ) ≤ δ) h.floor ha.le hδ.le).trans_eq
      (hx.trans (by ring))

theorem start_pos : 0 < start δ := (half_pos h.time).trans_le h.start_mem.1

theorem region (hs : start δ ≤ s) : rad δ s ∈ Ioc (1:ℝ) 2 := by
  have hp := h.start_pos.trans_le hs
  have hδ := h.charge.1
  refine ⟨rad_gt hδ hp,?_⟩
  have he : δ ≤ exp (4*π*s)-1 := by
    rw [le_sub_iff_add_le,add_comm]
    exact (log_le_iff_le_exp (by positivity)).mp
      (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hs)
  rw [rad]
  linarith [(div_le_one (Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity))).mpr he]

theorem rad_bound (hs : start δ ≤ s) : (rad δ s-1)*s ≤ t/α := by
  have hp := h.start_pos.trans_le hs
  have ha := h.positive
  have hδ := h.charge.1
  rw [rad,add_sub_cancel_left,div_mul_eq_mul_div,
    div_le_div_iff₀ (Spectrum.exp_sub_one_pos (by positivity)) ha]
  have hu := mul_le_mul_of_nonneg_left h.floor hδ.le
  have hv := mul_le_mul_of_nonneg_right hu hp.le
  rw [h.charge_eq] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left (add_one_le_exp (4*π*s)) h.time.le]

theorem speed_rad (hs : start δ ≤ s) :
    e.g (rad δ s) * (rad δ s)^2 = t^2 * W s / e.A 1 := by
  have hr := h.region hs
  have hx := zero_lt_one.trans hr.1
  have hp := h.start_pos.trans_le hs
  have ha := e.A_pos (r := 1) le_rfl
  have hd := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  have he := h.core (rad δ s) ⟨hr.1.le,by linarith [hr.2]⟩
  rw [Exterior.g,he.1,he.2,Layer.RN,W]
  field_simp
  unfold rad
  field_simp
  linear_combination exp (4*π*s) * (δ*e.A 1 + 4*π*t) * h.charge_eq

theorem drad (hs : start δ ≤ s) :
    HasDerivAt (rad δ) (-(t * W s / e.A 1)) s := by
  have hp := h.start_pos.trans_le hs
  have ha := e.A_pos (r := 1) le_rfl
  have hd := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  apply (((hasDerivAt_const s δ).fun_div
    (((hasDerivAt_id' s).const_mul (4*π)).exp.sub_const 1) hd.ne').const_add 1).congr_deriv
  unfold W
  field_simp
  linear_combination -4*π*exp (4*π*s) * h.charge_eq

theorem middle_floor (hr : 2 ≤ r) : α/25 ≤ e.g r := by
  rcases le_total r 6 with hu|hu
  · have hx : 1 ≤ r := by linarith
    have ha := h.floor.trans (e.lapse_mono (mem_Ici.mpr le_rfl) hx hx)
    rw [Exterior.g,div_eq_mul_one_div]
    exact mul_le_mul ha (h.layer ⟨by linarith,hu⟩) (by norm_num) (h.positive.le.trans ha)
  exact (by linarith [h.unit] : α/25 ≤ 1/2).trans (h.speed_half hu)

end Profile

theorem varying {a b C : ℝ} {F : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Icc a b, ∃ d, HasDerivAt F d r ∧ |d| ≤ C) :
    |F b-F a| ≤ C*(b-a) := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).choose_spec.1.differentiableAt)
    (fun x hx => by
      obtain ⟨d,hd',hd''⟩ := hd x hx
      rw [hd'.deriv,Real.norm_eq_abs]
      exact hd'')
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h

variable (Q : Solution (thermal e t) k (Ioi t))

def U (r : ℝ) := Q.rowA (t*12) (t*r)
def V (r : ℝ) := -(Q.terminal (t*12)).u (t*r)
def energy (r : ℝ) := Q.rowEnergy (t*12) (t*r)

theorem rowB_eq (ht : 0 < t) (r : ℝ) :
    Q.rowB (t*12) (t*r) = r^2 * V Q r := by
  rw [V,Solution.rowB]
  field_simp

theorem energy_eq (ht : 0 < t) (r : ℝ) :
    energy Q r = U Q r ^ 2 + r^4*V Q r ^ 2 := by
  rw [energy,U,Solution.rowEnergy,rowB_eq Q ht]
  ring

theorem dU (ht : 0 < t) (hr : 1 < r) :
    HasDerivAt (U Q) (k*t*r^2*V Q r/e.g r) r := by
  apply ((Q.drowA (t*12) (lt_mul_of_one_lt_right ht hr)).comp r
    ((hasDerivAt_id' r).const_mul t)).congr_deriv
  rw [thermal,mul_div_cancel_left₀ _ ht.ne',rowB_eq Q ht]
  ring

theorem dV (ht : 0 < t) (hr : 1 < r) :
    HasDerivAt (V Q) (-(k*t*U Q r/(e.g r*r^2))) r := by
  apply ((((Q.terminal (t*12)).du (lt_mul_of_one_lt_right ht hr)).comp r
    ((hasDerivAt_id' r).const_mul t)).neg).congr_deriv
  have hx := zero_lt_one.trans hr
  rw [thermal,mul_div_cancel_left₀ _ ht.ne',U,Solution.rowA]
  field_simp

theorem denergy (ht : 0 < t) (hr : 1 < r) :
    HasDerivAt (energy Q) (4*r^3*V Q r^2) r := by
  apply ((Q.drowEnergy (t*12) ht (lt_mul_of_one_lt_right ht hr)).comp r
    ((hasDerivAt_id' r).const_mul t)).congr_deriv
  have hx := zero_lt_one.trans hr
  rw [rowB_eq Q ht]
  field_simp

theorem energy_limit (hi : Incoming Q) (ht : 0 < t) :
    Tendsto (energy Q) (𝓝[>] 1) (𝓝 (Complex.normSq (Q.field (t*12)))) := by
  have hu : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hv : Tendsto (fun r : ℝ => t*r) (𝓝[>] 1) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_one] using hu.const_mul t
    · filter_upwards [self_mem_nhdsWithin] with r hr using lt_mul_of_one_lt_right ht hr
  have hp := (FreeEnd.direction hi (by norm_num) (Q.im.u (t*12)) (-Q.re.u (t*12))).comp hv
  have hz : Tendsto (fun r => (Q.terminal (t*12)).energy (t*r)) (𝓝[>] 1)
      (𝓝 (Complex.normSq (Q.field (t*12)))) := by
    rw [Solution.field, Complex.normSq_apply]
    rw [neg_sq,add_comm,sq,sq] at hp
    apply hp.congr'
    exact .of_forall fun _ => (Q.mix_energy _ _ _).symm
  have hh := (((hu.const_mul t).pow 4).mul hz).div_const (t^4)
  rw [mul_one,mul_div_cancel_left₀ _ (by positivity)] at hh
  exact hh.congr' (.of_forall fun _ => (Q.rowEnergy_eq _ _).symm)

end HawkingRadiation.ReferenceWave
