import HawkingRadiation.FixedEqualityCore
import HawkingRadiation.ReferenceWaveGeometry

/-! # The reference realizes the unclipped pressure

Along the smoothed layer the effective charge is the physical charge.
The compact equality limit thus identifies the pressure of the reference
and the speed used in the real-space coefficient.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Stability HawkingRadiation.Uniform

namespace Fixed
open Layer

variable [Calibration] {r δ : ℝ}

theorem smooth_uncharged (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hr : 6 ≤ r) :
    (exterior frameL_mem hδ).W r = 0 := by
  change r^2*(-2*(-Qr frameL δ r/2)) = 0
  rw [(vacuum_region frameL_mem hδ hr).2.2.1]
  ring

theorem smooth_core (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hr : 0 < r) (hr' : r ≤ 3) :
    (exterior frameL_mem hδ).W r = 1-δ := by
  change r^2*(-2*(-Qr frameL δ r/2)) = 1-δ
  rw [(core_region frameL_mem hδ hr hr').2.2.1]
  field_simp

theorem smooth_clipping (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hr : 1 ≤ r) :
    (exterior frameL_mem hδ).Z r = (exterior frameL_mem hδ).W r := by
  let e := exterior frameL_mem hδ
  have hp := zero_lt_one.trans_le hr
  have hb := Br_pos frameL r hδ
  have hb' : Br frameL δ r ≤ 2*r := by
    rcases le_total (back frameL δ r) 0 with hl|hu
    · rw [Br,Function.comp_apply,(B_ends frameL_mem δ).1 _ hl]
      linarith [hδ.1]
    have hx := aux_gt frameL_mem δ (back frameL δ r)
    rw [aux_eq_shape frameL δ hu,← ratio_back frameL_mem hδ] at hx
    linarith only [(lt_div_iff₀ hb).mp hx,hb]
  have hq : qr frameL δ r ∈ Icc (0:ℝ) (1/4) := q_mem δ _
  have hw : e.W r = qr frameL δ r * Br frameL δ r ^ 2 := by
    change r^2*(-2*(-(qr frameL δ r*Br frameL δ r^2/r^2)/2)) = _
    field_simp
  have hf : e.f r ≤ (1-Br frameL δ r/(2*r))^2 := by
    change 1-Br frameL δ r/r+qr frameL δ r*Br frameL δ r^2/r^2 ≤ _
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hq.2 (sq_nonneg (Br frameL δ r))]
  have hh := Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr hb'),hf⟩
  have hu : Br frameL δ r/2 ≤ e.u r := by
    unfold Exterior.u
    have hu := mul_le_mul_of_nonneg_left hh hp.le
    field_simp at hu
    linarith
  change min (e.u r^2) (max 0 (e.W r)) = e.W r
  rw [hw,max_eq_right (mul_nonneg hq.1 (sq_nonneg _))]
  exact min_eq_right (by linarith only [pow_le_pow_left₀ (by positivity) hu 2,
    mul_le_mul_of_nonneg_right hq.2 (sq_nonneg (Br frameL δ r))])

def comparisonFamily : ℝ → Exterior := Layer.family frameL_mem ∘ Layer.parameter frameL_mem

theorem comparison_limit :
    ColdLimit comparisonFamily (𝓝[>] (0:ℝ)) frameA frameM :=
  (Layer.attained frameL_mem).comp (Layer.parameter_tendsto frameL_mem)

theorem saturated (τ r : ℝ) : (comparisonFamily τ).V r = 0 := by
  have h : (comparisonFamily τ).E = (comparisonFamily τ).S := by
    unfold comparisonFamily
    simp only [Function.comp_apply,Layer.family]
    split <;> rfl
  rw [Exterior.V,h,sub_self,mul_zero]

end Fixed

namespace ColdLimit

variable [Calibration] {e : ℕ → Exterior} (h : ColdLimit e atTop frameA frameM) {ε : ℝ}

include h

theorem calibrated_reference :
    ColdLimit (fun n => Fixed.comparisonFamily (e n).τ) atTop frameA frameM :=
  Fixed.comparison_limit.comp h.temperatures

theorem reference_pressure (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, 1 ≤ r →
      |(Fixed.comparisonFamily (e n).τ).W r-Fixed.W r| < ε := by
  obtain ⟨s,hs,hh⟩ := (eventually_small.and (Ioo_mem_nhdsGT
    (by positivity : 0 < ε/45))).exists
  have h₁ := h.calibrated_reference
  have ht := (Layer.parameter_tendsto frameL_mem).comp h.temperatures
  filter_upwards [h₁.contact_near (le_refl 60) hs,h.temperatures.eventually (Layer.parameter_spec frameL_mem),
    (tendsto_nhdsWithin_iff.mp ht).1.eventually_lt_const hε] with n hn hδ hu r hr
  have heq : Fixed.comparisonFamily (e n).τ = Layer.exterior frameL_mem hδ.1 := Layer.family_eq _ hδ.1
  rcases le_total r (101/100) with hlow|hmid
  · rw [heq,Fixed.smooth_core hδ.1 (zero_lt_one.trans_le hr) (by linarith),
      (Fixed.short_core hlow).2.2,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hδ.1.1]
    exact hu
  rcases le_total r 6 with hmn|hhigh
  · have hh' := (Fixed.fields_estimate hn ⟨hmid,hmn⟩).2.2
    rw [heq,← Fixed.smooth_clipping hδ.1 hr,← heq]
    exact hh'.trans_lt (by linarith only [hh.2])
  have ht := Fixed.tail (show radius 0 ≤ r by
    linarith [(Fixed.radius_mem (left_mem_Icc.mpr (by norm_num))).2])
  rw [heq,Fixed.smooth_uncharged hδ.1 hhigh,ht.2.2,sub_zero,abs_zero]
  exact hε

end ColdLimit

theorem Fixed.reference_speed {r : ℝ} (hr : 2 ≤ r) :
    ReferenceWave.limitSpeed r = Fixed.g r := by
  obtain ⟨τ,hτ⟩ := exists_seq_tendsto (α := ℝ) (𝓝[>] (0:ℝ))
  have hc : Cold (reference ∘ τ) := by
    exact (hτ.mono_right nhdsWithin_le_nhds).congr'
      ((hτ.eventually reference_temperature).mono fun _ hh => hh.symm)
  have he : Tendsto (slope (reference ∘ τ) (sphericalPower ∘ reference ∘ τ))
      atTop (𝓝 sigmaStar) := by
    apply (reference_spherical_slope.comp hτ).congr'
    filter_upwards [hτ.eventually reference_temperature] with n hn
    simp only [slope,Function.comp_apply,hn,sphericalPower]
  exact tendsto_nhds_unique ((ReferenceWave.speed_limit hr).comp hτ)
    ((hc.fixed_geometry he (b := r) (by norm_num : (1:ℝ)<2)).2.2.2.tendsto_at ⟨hr,le_rfl⟩)

end HawkingRadiation
