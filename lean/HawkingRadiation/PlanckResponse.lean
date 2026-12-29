import HawkingRadiation.BinetIdentity

/-! Exact thermal average of the finite response, before the drift of the
mass parameter is added. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real

def response (μ A b M a : ℝ) :=
  (2*(M-cPlus μ-cMinus A)-4)*a^2 +
  2*bPlus μ 0*a^2*(1-log a-eulerMascheroniConstant) +
  2*bMinus A b*(a^2*(1-cosineSeries a)-a*sineFactor a) +
  2*cMinus A*b*a*sineFactor a +
  π/2*cPlus μ*cMinus A*a^2*sineFactor a +
  (cPlus μ)^2*π^2*a^2/12 + (cMinus A)^2*a^2*riccatiLimit a

private structure T (f : ℝ → ℝ) (c : ℝ) : Prop where
  int : IntegrableOn (fun a => a^3*occupation a*f a) (Ioi 0)
  avg : average f = c

variable {f g : ℝ → ℝ} {c d : ℝ}

private lemma T.add (hf : T f c) (hg : T g d) : T (fun a => f a + g a) (c+d) := by
  constructor
  · simp_rw [mul_add (_ * occupation _) (f _)]
    exact hf.int.add hg.int
  · rw [← hf.avg, ← hg.avg]
    unfold average
    simp_rw [mul_add (_ * occupation _) (f _), integral_add hf.int hg.int, add_div]

private lemma T.mul (hf : T f c) (b : ℝ) : T (fun a => b*f a) (b*c) := by
  constructor
  · simp_rw [mul_left_comm (_ * occupation _) b]
    exact hf.int.const_mul b
  · rw [← hf.avg]
    unfold average
    simp_rw [mul_left_comm (_ * occupation _) b, integral_const_mul, mul_div_assoc]

private lemma T.congr (hf : T f c) (he : ∀ a > 0, f a = g a) (hc : c = d) : T g d := by
  have hh : (fun a => a^3*occupation a*f a) =ᵐ[volume.restrict (Ioi 0)]
      fun a => a^3*occupation a*g a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    rw [he a ha]
  refine ⟨hf.int.congr hh, ?_⟩
  rw [← hc, ← hf.avg]
  unfold average
  rw [integral_congr_ae hh]

private lemma thermal_int {p : ℕ} (hp : 0 < p) :
    IntegrableOn (fun a => a^p*occupation a) (Ioi 0) := by
  have hs := Real.summable_one_div_nat_pow.mpr (by omega : 1 < p+1)
  have hz := hs.tsum_pos (fun _ => by positivity) 1 (by norm_num)
  by_contra hn
  have he := planck_moment hs.hasSum
  rw [integral_undef hn] at he
  exact (mul_pos (by positivity) hz).ne he

private lemma unit_T : T (fun _ => 1) 1 := by
  constructor
  · simpa only [mul_one] using thermal_int (by decide : 0 < 3)
  · simp [average, planck_third]

private lemma square_T : T (fun a => a^2) h := by
  refine ⟨(thermal_int (by decide : 0 < 5)).congr ?_, average_second⟩
  filter_upwards with a
  ring

private lemma log_T : T (fun a => a^2*(log a + eulerMascheroniConstant)) dZero := by
  have hx (a : ℝ) : a^3*occupation a*(a^2*(log a+eulerMascheroniConstant)) =
      a^5*occupation a*(log a+eulerMascheroniConstant) := by ring
  constructor
  · simp_rw [hx, mul_add (_ * occupation _) (log _)]
    exact planck_log_integrable.add ((thermal_int (by decide : 0 < 5)).mul_const _)
  · unfold average
    simp_rw [hx, logMoment]

private lemma sine_int (p : ℕ) :
    IntegrableOn (fun a => a^3*occupation a*(a^p*sineFactor a)) (Ioi 0) := by
  refine ((thermal_int (by omega : 0 < 4+p)).mul_const (π^2/6)).mono'
    (Measurable.aestronglyMeasurable (by unfold occupation sineFactor; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 < a := ha
  have hs : |sineFactor a| ≤ a*(π^2/6) := by
    rw [← sine_transform ha', ← Real.norm_eq_abs, ← unit_thermal_first, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (unit_thermal_int.const_mul a) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hp := sub_pos.mpr (one_lt_exp_iff.mpr ht')
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))) hp.le
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*π*a))
  have hp : 0 < a^3*occupation a * a^p := by unfold occupation; positivity
  rw [← mul_assoc,Real.norm_eq_abs, abs_mul, abs_of_pos hp, pow_add]
  exact (mul_le_mul_of_nonneg_left hs hp.le).trans_eq (by ring)

private lemma hyp_T : T (fun a => a^2/(sinh (π*a))^2) (5/π*(2/π-meanA)) := by
  refine ⟨(thermal_int (by decide : 0 < 3)).mono'
    (Measurable.aestronglyMeasurable (by unfold occupation; fun_prop)) ?_, average_hyperbolic⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 < a := ha
  have hs : a ≤ sinh (π*a) := (show a ≤ π*a by nlinarith [pi_gt_three]).trans
    (self_le_sinh_iff.mpr (by positivity))
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*π*a))
  have hp : 0 < a^3*occupation a := by unfold occupation; positivity
  have hx := ha'.trans_le hs
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right hp.le ((div_le_one (by positivity)).mpr (by gcongr))

private lemma scale (f : ℝ → ℝ) (a : ℝ) :
    f (2*π*a/(2*π))*weight (2*π*a) = (240/(2*π)) * (a^3*occupation a*f a) := by
  rw [mul_div_cancel_left₀ a (by positivity)]
  unfold weight Spectrum.p occupation
  field_simp
  ring

private lemma scale_int (f : ℝ → ℝ) :
    IntegrableOn (fun k => f (k/(2*π))*weight k) (Ioi 0) ↔
      IntegrableOn (fun a => a^3*occupation a*f a) (Ioi 0) := by
  have hi := integrableOn_Ioi_comp_mul_left_iff
    (fun k => f (k/(2*π))*weight k) 0 (by positivity : 0 < 2*π)
  simp_rw [scale, mul_zero] at hi
  rw [← hi]
  constructor
  · intro h
    refine (h.const_mul (2*π/240)).congr ?_
    filter_upwards with a
    field_simp
  · exact fun h => h.const_mul _

private lemma cos_T : T (fun a => a^2*cosineSeries a) (dZero+1/12) :=
  ⟨(scale_int _).mp planck_cosineSeries_integrable, average_cosineSeries⟩

private lemma response_T (μ A b M : ℝ) :
    T (response μ A b M) (4*gamma μ A b 0 M meanA dZero - 2*π*(-(μ/(2*A)))*meanA) := by
  have s₁ : T (fun a => a*sineFactor a) ((3-π*meanA)/2) :=
    ⟨by simpa only [pow_one] using sine_int 1, average_sine_first⟩
  have s₂ : T (fun a => a^2*sineFactor a) (2*meanA-π*h/2) :=
    ⟨sine_int 2, average_sine_second⟩
  have t₁ := square_T.mul (2*(M-cPlus μ-cMinus A)-4)
  have t₂ := (square_T.add (log_T.mul (-1))).mul (2*bPlus μ 0)
  have t₃ := ((square_T.add (cos_T.mul (-1))).add (s₁.mul (-1))).mul (2*bMinus A b)
  have t₄ := s₁.mul (2*cMinus A*b)
  have t₅ := s₂.mul (π/2*cPlus μ*cMinus A)
  have t₆ := square_T.mul ((cPlus μ)^2*π^2/12)
  have t₇ := (((square_T.mul (π^2/12)).add (unit_T.mul (-1/4))).add
    (hyp_T.mul (π^2/4))).mul ((cMinus A)^2)
  apply ((((((t₁.add t₂).add t₃).add t₄).add t₅).add t₆).add t₇).congr
  · intro a ha
    have hh : a^2*riccatiLimit a =
        π^2/12*a^2 - 1/4 + π^2/4*(a^2/(sinh (π*a))^2) := by
      unfold riccatiLimit
      rw [mul_add, mul_sub, show a^2*(1/(4*a^2)) = 1/4 by field_simp]
      ring
    unfold response
    rw [mul_assoc ((cMinus A)^2), hh]
    ring
  · rw [gamma_eq_contributions]
    unfold contributions
    ring

theorem planck_response_integrable (μ A b M : ℝ) :
    IntegrableOn (fun k => response μ A b M (k/(2*π))*weight k) (Ioi 0) :=
  (scale_int _).mpr (response_T μ A b M).int

theorem planck_response (μ A b M : ℝ) :
    (∫ k in Ioi 0, response μ A b M (k/(2*π))*weight k) =
      4*gamma μ A b 0 M meanA dZero - 2*π*(-(μ/(2*A)))*meanA := by
  have he := integral_comp_mul_left_Ioi'
    (fun k => response μ A b M (k/(2*π))*weight k) 0 (by positivity : 0 < 2*π)
  simp_rw [scale, mul_zero, smul_eq_mul, integral_const_mul] at he
  rw [← he, ← (response_T μ A b M).avg]
  unfold average
  rw [planck_third]
  field_simp

end HawkingRadiation.Finite
