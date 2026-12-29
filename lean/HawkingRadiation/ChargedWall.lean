import HawkingRadiation.ChargedNearWall

/-! # Uniform thermal error estimate for the charged wall -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

variable {e : Exterior} {t τ k D N r : ℝ} {w : Probe e t k D N}

theorem integral_rem (hk : 0 < k) (ht : 0 < t) (ha : t*12 ≤ 1) :
    IntervalIntegrable (rem t k) volume (t*12) 1 ∧
    (∫ x in (t*12)..1, rem t k x) ≤ (2*nearC k+boundedC k)*t := by
  let F (x : ℝ) := -2*nearC k*t*√(t/x)+boundedC k*t*x
  have hp : 0 < t*12 := by positivity
  have hd (x : ℝ) (hx : x ∈ uIcc (t*12) 1) : HasDerivAt F (rem t k x) x := by
    rw [uIcc_of_le ha] at hx
    have hu := hp.trans_le hx.1
    have hv := div_pos ht hu
    have he := ((hasDerivAt_const _ t).fun_div (hasDerivAt_id' x) hu.ne').sqrt hv.ne'
    apply ((he.const_mul (-2*nearC k*t)).fun_add
      ((hasDerivAt_id' x).const_mul (boundedC k*t))).congr_deriv
    have hs := sqrt_pos_of_pos hv
    unfold rem
    field_simp
    have hh : x*√(t/x)^2=t := by rw [sq_sqrt hv.le]; field_simp
    linear_combination -nearC k*hh
  have hc : ContinuousOn (rem t k) (Icc (t*12) 1) := by
    intro x hx
    have hx' := hp.trans_le hx.1
    unfold rem
    fun_prop (disch := positivity)
  have hi := hc.intervalIntegrable_of_Icc ha (μ := volume)
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hn : 0 ≤ nearC k := by unfold nearC poleC localC Outer.force; positivity
  have hb : 0 ≤ boundedC k := by unfold boundedC Outer.bounded Outer.force; positivity
  have hs : √(t/(t*12)) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hp).mpr (by linarith))
  unfold F
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ nearC k*t by positivity),
    show 0 ≤ boundedC k*t^2 by positivity,
    show 0 ≤ nearC k*t*√(t/1) by positivity]

def costError (k : ℝ) := 2*nearC k+boundedC k+farC k+144*k^2+18*k^2*log 12
def firstWall (k : ℝ) := π*k*2 + 18*k^2 + costError k + (k*12)^2
def secondWall (k : ℝ) := costError k + (k*12)^2 + 2*(firstWall k)^2

namespace Cut
variable (h : Cut w τ)
include h

theorem drift_bound : |drift τ k| ≤ 18*k^2 := by
  have hh := pow_le_pow_left₀ (zero_le_one.trans h.M.1) h.M.2 2
  rw [drift,abs_mul,abs_of_nonneg (sq_nonneg k)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [abs_le]
  constructor <;> linarith only [hh,h.q.1,h.q.2,sq_nonneg (mass τ)]

theorem cost_integrable : IntegrableOn
    (fun r => cost τ w r-mass τ*ReferenceWave.Outer.flat k r) (Ioi (t*12)) :=
  h.integral_bound.1.sub (((Outer.flat_integrable h.freq).mono_set
    (Ioi_subset_Ioi (h.time.trans h.wall).le)).const_mul _)


theorem far_integral (ha : t*12 ≤ 1) :
    |∫ r in Ioi (1:ℝ), cost τ w r-mass τ*ReferenceWave.Outer.flat k r| ≤ farC k*t := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul (farC k*t)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
    have hp : (1:ℝ) ≤ x := le_of_lt hx'
    rw [Real.norm_eq_abs, Real.rpow_neg (zero_le_one.trans hp),
      Real.rpow_two, ← div_eq_mul_inv]
    exact h.far_wall ha hp
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num

theorem near_integral (ha : t*12 ≤ 1) :
    |(∫ r in (t*12)..1, cost τ w r-mass τ*ReferenceWave.Outer.flat k r) -
      drift τ k*t*log (1/(t*12))| ≤ (2*nearC k+boundedC k)*t := by
  have hp := h.time.trans h.wall
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
    (h.cost_integrable.mono_set Ioc_subset_Ioi_self)
  have hr := integral_rem h.freq h.time ha
  have hd : IntervalIntegrable (fun x => drift τ k*t*x⁻¹) volume (t*12) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    intro x hx
    have hx' := hp.trans_le hx.1
    fun_prop (disch := positivity)
  have hu : 0 ∉ uIcc (t*12) 1 := by rw [uIcc_of_le ha]; exact fun hx => hp.not_ge hx.1
  rw [← integral_inv hu,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi hd,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans
    ((intervalIntegral.integral_mono_on ha (hi.sub hd).norm hr.1 ?_).trans hr.2)
  intro x hx
  rw [Real.norm_eq_abs,mul_assoc (drift τ k),← div_eq_mul_inv]
  exact h.near_wall hx.1 hx.2

theorem initial :
    |mass τ*(π*k)-mass τ*(∫ r in Ioi (t*12), ReferenceWave.Outer.flat k r)| ≤ 144*k^2*t := by
  have ha := h.time.trans h.wall
  have hi := Outer.flat_integrable h.freq
  rw [← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans h.M.1)]
  refine (mul_le_mul_of_nonneg_right h.M.2 (abs_nonneg _)).trans ?_
  rw [← show (∫ r in Ioi 0, ReferenceWave.Outer.flat k r) = π*k from
    Schwarzschild.flat_scaled h.freq,intervalIntegral.integral_Ioi_sub_Ioi hi ha.le,
    intervalIntegral.integral_of_le ha.le,← Real.norm_eq_abs]
  have hh := norm_setIntegral_le_of_norm_le_const
    (show volume (Ioc 0 (t*12)) < ⊤ by rw [Real.volume_Ioc]; finiteness)
    (f := ReferenceWave.Outer.flat k) (C := 6*k^2) (fun _ hx => by
      rw [Real.norm_eq_abs]
      exact Outer.flat_bound h.freq hx.1)
  rw [Real.volume_real_Ioc,sub_zero,max_eq_left ha.le] at hh
  linarith only [hh]

theorem cost_error (ha : t*12 ≤ 1) :
    |(∫ r in Ioi (t*12), cost τ w r)-mass τ*(π*k)-drift τ k*t*log (1/t)| ≤ costError k*t := by
  have ht := h.time
  have hp := ht.trans h.wall
  have h₀ := h.initial
  have h₁ := h.near_integral ha
  have h₂ := h.far_integral ha
  have hf := ((Outer.flat_integrable h.freq).mono_set (Ioi_subset_Ioi hp.le)).const_mul (mass τ)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi h.cost_integrable ha,
    integral_sub h.integral_bound.1 hf,integral_const_mul,
    show 1/(t*12)=(1/t)/12 by ring,log_div (by positivity) (by norm_num)] at h₁
  have h₃ := mul_le_mul_of_nonneg_right h.drift_bound
    (mul_nonneg ht.le (log_nonneg (by norm_num : (1:ℝ) ≤ 12)))
  rw [costError,abs_le]
  constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,
    h₃,mul_le_mul_of_nonneg_right (le_abs_self (drift τ k))
      (mul_nonneg ht.le (log_nonneg (by norm_num : (1:ℝ) ≤ 12))),
    mul_le_mul_of_nonneg_right (neg_le_abs (drift τ k))
      (mul_nonneg ht.le (log_nonneg (by norm_num : (1:ℝ) ≤ 12)))]

theorem reciprocal_error (ha : t*12 ≤ 1) :
    |N⁻¹-1+mass τ*(π*k)*t+drift τ k*t^2*log (1/t)| ≤ (costError k+(k*12)^2)*t^2 := by
  have hh := mul_le_mul_of_nonneg_left (h.cost_error ha) h.time.le
  conv_lhs at hh => lhs; rw [← abs_of_pos h.time]
  rw [← abs_mul] at hh
  rw [h.inverse,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,sq_nonneg (k*(t*12))]

theorem first_inverse (ha : t*12 ≤ 1) : |N⁻¹-1| ≤ firstWall k*t := by
  have ht := h.time
  have hk := h.freq
  have hu : t ≤ 1 := by linarith
  have hl := log_nonneg ((one_le_div ht).mpr hu)
  have he : t*log (1/t) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 1/t)) ht.le
    rw [mul_sub,mul_one,mul_one_div,div_self ht.ne'] at hh
    linarith
  have hd : |drift τ k*t^2*log (1/t)| ≤ 18*k^2*t := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg hl]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.drift_bound
      (sq_nonneg _)) hl).trans ?_
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 18*k^2*t)]
  have hw := h.reciprocal_error ha
  have hz : 0 ≤ costError k+(k*12)^2 :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hw) (sq_pos_of_pos ht)
  have hs := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) hz
  have hh := mul_le_mul_of_nonneg_right h.M.2 (by positivity : 0 ≤ π*k*t)
  have hm := mul_nonneg (zero_le_one.trans h.M.1) (by positivity : 0 ≤ π*k*t)
  rw [firstWall,abs_le]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
    (abs_le.mp hw).1,(abs_le.mp hw).2,hs,hh,hm]

theorem first_bound (ha : t*12 ≤ 1) : |N-1| ≤ 2*firstWall k*t := by
  have hn := h.density_mem
  have hh := mul_le_mul hn.2 (h.first_inverse ha) (abs_nonneg _) (by norm_num)
  rw [show N-1 = -(N*(N⁻¹-1)) by rw [mul_sub,mul_inv_cancel₀ hn.1.ne']; ring,
    abs_neg,abs_mul,abs_of_pos hn.1,mul_assoc]
  exact hh

theorem second_bound (ha : t*12 ≤ 1) :
    |N-1-mass τ*(π*k)*t-drift τ k*t^2*log (1/t)| ≤ secondWall k*t^2 := by
  have hn := h.density_mem
  have hh := mul_le_mul hn.2
    (pow_le_pow_left₀ (abs_nonneg _) (h.first_inverse ha) 2) (sq_nonneg _) (by norm_num)
  rw [sq_abs] at hh
  have he : N-1 = N*(N⁻¹-1)^2-(N⁻¹-1) := by have := hn.1; field_simp; ring
  have hw := h.reciprocal_error ha
  rw [he,secondWall,abs_le]
  constructor <;> linarith only [hh,(abs_le.mp hw).1,(abs_le.mp hw).2,
    mul_nonneg hn.1.le (sq_nonneg (N⁻¹-1))]

end Cut

theorem tame_costError : Tame costError := by
  unfold costError nearC poleC localC boundedC Outer.bounded Outer.force farC
  repeat' first | exact Tame.const _ | exact Tame.var | apply Tame.pow | apply Tame.mul | apply Tame.add

theorem tame_firstWall : Tame firstWall := by
  unfold firstWall
  repeat' first | exact tame_costError | exact Tame.const _ | exact Tame.var | apply Tame.pow |
    apply Tame.mul | apply Tame.add

theorem tame_secondWall : Tame secondWall := by
  unfold secondWall
  repeat' first | exact tame_firstWall | exact tame_costError | exact Tame.const _ | exact Tame.var |
    apply Tame.pow | apply Tame.mul | apply Tame.add

end HawkingRadiation.Charged
