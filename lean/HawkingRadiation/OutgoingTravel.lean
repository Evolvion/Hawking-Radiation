import HawkingRadiation.OutgoingOffset

/-! # The outgoing phase relative to the limiting static profile -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall.Window
open HawkingRadiation.Uniform Density Transfer

variable {e : Exterior} {t ρ k r b : ℝ} {w : Wave (thermal e t) k (Ioi t)}
  (h : Window e t ρ)
include h

theorem kernel_difference (hw : Reflecting w (t*ρ)) (hk : 0 < k)
    (hb : b ≤ reach t) (he : k*b = 1/2) (hr : r ∈ Icc (t*ρ) b) :
    |kernel w r-ReferenceWave.travel (profile t) r| ≤
      (16*k^2+8) + (8*deviation e t ρ)/r^2 := by
  have ht := h.positive
  have hg := thermal_speed e ht
  have ha := h.above.trans_le hr.1
  have hp := ht.trans ha
  have hf (x : ℝ) (hx : x ∈ Icc (t*ρ) b) := h.floor ⟨hx.1,hx.2.trans hb⟩
  have hh : (0:ℝ) < 1/2 := by norm_num
  have h₁ := hw.field_lower hg hk h.above hh hf hr
  have h₂ := hw.field_floor hg hk h.above hh hf he.le hr
  have h₃ := hw.field_le_one hg h.above hr.1
  have h₄ := h.profile_mem hr.1
  have hs := hf r hr
  have hd := h.speed_deviation ⟨hr.1,hr.2.trans hb⟩
  have hu : 0 ≤ 1 - w.u r^2 := by linarith only [h₃,sq_nonneg (w.v r)]
  have hv : 1 - w.u r^2 ≤ 2*k^2*r^2 := by
    norm_num at h₁
    linarith only [h₁,sq_nonneg (w.u r-1),sq_nonneg (k*r)]
  have hl := (mul_le_of_le_one_left hu (hg.le ha)).trans hv
  have hm : 1/8 ≤ thermal e t r * w.u r^2 * profile t r := by
    have hu' : 1/2 ≤ w.u r^2 := by nlinarith
    have hf' := mul_le_mul hs hu' hh.le (hh.le.trans hs)
    exact (by norm_num : (1:ℝ)/8 ≤ 1/2*(1/2)*(1/2)).trans
      (mul_le_mul hf' h₄.1 hh.le (by positivity))
  have hs' : 0 < thermal e t r := hg.pos ha
  have he' : 0 < profile t r := hh.trans_le h₄.1
  have hu' : 0 < w.u r := by linarith
  have hi : |profile t r-thermal e t r*w.u r^2| ≤ deviation e t ρ+r^2+2*k^2*r^2 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,hl,
      mul_nonneg hs'.le hu,sq_nonneg (k*r)]
  rw [kernel,ReferenceWave.travel,show
    1/(thermal e t r*r^2*w.u r^2)-1/(profile t r*r^2) =
    (profile t r-thermal e t r*w.u r^2)/(thermal e t r*w.u r^2*profile t r*r^2)
      by field_simp,abs_div,abs_of_pos (by positivity :
      0 < thermal e t r*w.u r^2*profile t r*r^2)]
  have hd' := deviation_nonneg e t ρ
  refine (div_le_div₀ (by positivity) hi (by positivity)
    (mul_le_mul_of_nonneg_right hm (sq_nonneg _))).trans_eq ?_
  field_simp
  ring

theorem kernel_integral (hw : Reflecting w (t*ρ)) (hk : 0 < k)
    (ha : t*ρ ≤ b) (hb : b ≤ reach t) (he : k*b = 1/2) :
    |(∫ r in t*ρ..b, kernel w r) - ∫ r in t*ρ..b, ReferenceWave.travel (profile t) r| ≤
      (16*k^2+8)*b + 8*deviation e t ρ/t := by
  let D := 8*deviation e t ρ
  have ht := h.positive
  have hp := ht.trans h.above
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (deviation_nonneg _ _ _)
  have hg := thermal_speed e ht
  have hf (x : ℝ) (hx : x ∈ Icc (t*ρ) b) := h.floor ⟨hx.1,hx.2.trans hb⟩
  have hu (x : ℝ) (hx : x ∈ Icc (t*ρ) b) : 0 < w.u x :=
    lt_of_lt_of_le (by norm_num) (hw.field_floor hg hk h.above (by norm_num) hf he.le hx)
  have hi : IntervalIntegrable (kernel w) volume (t*ρ) b := (Reflecting.kernel_continuous hg h.above hu).intervalIntegrable_of_Icc ha
  have hj := h.travel_int ha
  have hd (x : ℝ) (hx : x ∈ Icc (t*ρ) b) : HasDerivAt (fun r => -(D/r)) (D/x^2) x := by
    refine (((hasDerivAt_const x D).fun_div (hasDerivAt_id' x) (hp.trans_le hx.1).ne').neg).congr_deriv ?_
    ring
  have hm : IntervalIntegrable (fun x => D/x^2) volume (t*ρ) b := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    intro x hx
    have hh := hp.trans_le hx.1
    fun_prop (disch := positivity)
  have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha
    (f := fun r => -(D/r)) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) hm
  rw [← intervalIntegral.integral_sub hi hj,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans
    ((intervalIntegral.integral_mono_on ha (hi.sub hj).norm
      ((intervalIntegrable_const (c:=16*k^2+8)).add hm) ?_).trans ?_)
  · intro x hx
    rw [Real.norm_eq_abs]
    exact h.kernel_difference hw hk hb he hx
  rw [intervalIntegral.integral_add intervalIntegrable_const hm,he',
    intervalIntegral.integral_const,smul_eq_mul]
  have hb' := hp.trans_le ha
  have hl := div_le_div_of_nonneg_left hD ht h.above.le
  change _ ≤ (16*k^2+8)*b + D/t
  linarith only [hl,show 0 ≤ D/b by positivity,show 0 ≤ (16*k^2+8)*(t*ρ) by positivity]

def tolerance (e : Exterior) (t ρ : ℝ) := 8*deviation e t ρ + 2*√t

theorem phase (hw : Reflecting w (t*ρ)) (hk : 0 < k)
    (ha : t*ρ ≤ b) (hb : b ≤ reach t) (he : k*b = 1/2) :
    |Transfer.θ w (t*ρ) b/ρ^2-k*t*offset ρ| ≤ 12*k^2*t^2 + k*t*tolerance e t ρ := by
  have ht := h.positive
  have hp := h.pos
  have hb' := (ht.trans h.above).trans_le ha
  have hl := h.kernel_integral hw hk ha hb he
  have hu := h.travel ha
  have he' : 2*t/b=4*k*t := by field_simp; linarith only [he]
  rw [he'] at hu
  have hh : t*b ≤ √t/4 := by
    refine (mul_le_mul_of_nonneg_left hb ht.le).trans_eq ?_
    unfold reach
    field_simp
    rw [sq_sqrt ht.le]
  have hv := abs_sub_le (t * ∫ r in t*ρ..b, kernel w r)
    (t * ∫ r in t*ρ..b, ReferenceWave.travel (profile t) r) (offset ρ)
  rw [← mul_sub t, abs_mul,abs_of_pos ht] at hv
  have hi : |t * (∫ r in t*ρ..b, kernel w r) - offset ρ| ≤ 12*k*t+tolerance e t ρ := by
    have hc := hv.trans (add_le_add (mul_le_mul_of_nonneg_left hl ht.le) hu)
    rw [mul_add,mul_div_cancel₀ _ ht.ne'] at hc
    unfold tolerance
    linarith only [hc,hh,congrArg (fun x => 16*k*t*x) he]
  rw [Transfer.θ,show k*(t*ρ)^2*(∫ r in t*ρ..b, kernel w r)/ρ^2-k*t*offset ρ =
    k*t*(t*(∫ r in t*ρ..b, kernel w r)-offset ρ) by field_simp,
    abs_mul,abs_of_pos (mul_pos hk ht)]
  exact (mul_le_mul_of_nonneg_left hi (mul_pos hk ht).le).trans_eq (by ring)

end HawkingRadiation.FixedWall.Window
