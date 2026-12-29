import HawkingRadiation.HarmonicOuterRates

/-! # A primitive for the static outer density -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.OuterEnd

def rest (x : ℝ) := Outer.density0 muStar 1 x - Outer.drift 1 muStar/x
def base := muStar*staticPart (Outer.density0 muStar 1) 12 1 (Outer.drift 1 muStar) - 12^2

def factor (x : ℝ) := -2+6*muStar/x-4*muStar^2/x^2
def primitive (x : ℝ) := factor x*field x - 2*speed x*flux x/x - x^2 - muStar*x -
    muStar*Outer.drift 1 muStar*log x

variable {x r : ℝ}

theorem rest_cont : ContinuousOn rest (Ici 12) := by
  intro x hx
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  change ContinuousWithinAt (fun y => (3-4*muStar/y)*(-(field y)*2)/y^2-1^2-
    Outer.drift 1 muStar/y) (Ici 12) x
  have hh : 6 < x := lt_of_lt_of_le (by norm_num) hx
  have hf := (field_deriv hh).continuousAt
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem integrable : IntegrableOn rest (Ioi 12) := by
  refine integrable_decay (C:=5000) (by norm_num) (by norm_num : (1/2-2:ℝ) < -1)
    rest_cont ?_
  filter_upwards [eventually_ge_atTop 12] with x hx
  have hp : 0 < x := by linarith
  have hm := muStar_pos
  have hu := muStar_lt_two
  have hh : rest x = ((-6+8*muStar/x)*fieldError x - 20/3*muStar^2)/x^2 := by
    unfold rest fieldError field Outer.density0 Outer.drift
    field_simp
    ring
  have hb : |-6+8*muStar/x| ≤ 6 := by
    rw [abs_le]
    constructor
    · linarith [show 0 < 8*muStar/x by positivity]
    linarith [show 8*muStar/x ≤ 12 from (div_le_iff₀ hp).mpr (by linarith)]
  rw [hh,abs_div,abs_of_pos (sq_pos_of_pos hp),rpow_sub hp,← sqrt_eq_rpow,rpow_two,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 20/3*muStar^2)]
  have he := mul_le_mul hb (error_field_bound hx) (abs_nonneg _) (by norm_num)
  have hl : 1 ≤ √x := by exact Real.one_le_sqrt.mpr (by linarith)
  nlinarith

theorem factor_deriv (hx : 6 < x) :
    HasDerivAt factor (-6*muStar/x^2+8*muStar^2/x^3) x := by
  have hp : 0 < x := by linarith
  refine ((((hasDerivAt_const x (6*muStar)).fun_div (hasDerivAt_id' x) hp.ne').const_add
    (-2)).fun_sub ((hasDerivAt_const x (4*muStar^2)).fun_div ((hasDerivAt_id' x).fun_pow 2)
      (sq_pos_of_pos hp).ne')).congr_deriv ?_
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem deriv (hx : 6 < x) : HasDerivAt primitive (muStar*rest x) x := by
  have hp : 0 < x := by linarith
  have hs := positive hx
  have hu : 0 < x-muStar := by linarith [muStar_lt_two]
  have hg := ((((speed_deriv hx).const_mul 2).fun_mul (flux_deriv hx)).fun_div
    (hasDerivAt_id' x) hp.ne')
  refine (((((factor_deriv hx).fun_mul (field_deriv hx)).fun_sub hg).fun_sub
    ((hasDerivAt_id' x).fun_pow 2)).fun_sub ((hasDerivAt_id' x).const_mul muStar)).fun_sub
      ((hasDerivAt_log hp.ne').const_mul (muStar*Outer.drift 1 muStar)) |>.congr_deriv ?_
  unfold factor rest field Outer.density0
  unfold speed Transfer.schwarzschild at hs ⊢
  field_simp
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 base) := by
  have hh := (intervalIntegral_tendsto_integral_Ioi 12 integrable tendsto_id).const_mul muStar
  have hw := hh.add_const (primitive 12)
  have he : muStar*(∫ x in Ioi 12, rest x) + primitive 12 = base := by
    rw [primitive,flux_zero,field_zero]
    unfold base staticPart rest
    ring
  rw [he] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_ge_atTop 12] with r hr
  have hi := ((rest_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
    (μ:=volume) hr).const_mul muStar
  have hd (x : ℝ) (hx : x ∈ uIcc 12 r) : 6 < x := by
    rw [uIcc_of_le hr] at hx
    linarith [hx.1]
  simp only [id_eq]
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => deriv (hd x hx)) hi,sub_add_cancel]

end HawkingRadiation.ReferenceWave.OuterEnd
