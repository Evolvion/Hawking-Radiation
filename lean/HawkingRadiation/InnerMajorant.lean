import HawkingRadiation.InnerTail

/-! # Integrable majorants outside the low frequency pole -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

def cap (B k : ℝ) := B*(1+k)

def envelope (B k : ℝ) :=
  (majorant (cap B k) k + 7*B^5*exp (k/3))*HawkingRadiation.weight k

variable {B k t : ℝ}

theorem cap_ge (hB : 0 ≤ B) (hk : 0 < k) : B ≤ cap B k :=
  le_mul_of_one_le_right hB (le_add_of_nonneg_right hk.le)

theorem cap_freq (hB : 1 ≤ B) (hk : 0 < k) : k ≤ cap B k :=
  (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hB)

theorem cap_pos (hB : 0 < B) (hk : 0 < k) : 0 < cap B k :=
  hB.trans_le (cap_ge hB.le hk)

theorem majorant_pos (q : ℝ) (hq : 0 < q) (hk : 0 < k) : 0 < majorant q k := by
  unfold majorant
  positivity

theorem envelope_pos (hB : 0 < B) (hk : 0 < k) : 0 < envelope B k :=
  mul_pos (add_pos (majorant_pos _ (cap_pos hB hk) hk) (by positivity)) (weight_pos hk)

private theorem gamma_half (n : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-(2/3)*x)*x^n) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (-1:ℝ) < (n:ℝ))
    (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 2/3)
  simpa only [Real.rpow_natCast, Real.rpow_one, mul_comm] using hh

private theorem pole_moment (n : ℕ) :
    IntegrableOn (fun x => x^n*((1+1/x^2)*HawkingRadiation.weight x)) (Ioi 0) := by
  have hi := ((Spectrum.gamma_int (n+1)).add (Spectrum.gamma_int n)).const_mul (15/π^4)
  have hc : ContinuousOn (fun x => x^n*((1+1/x^2)*HawkingRadiation.weight x)) (Ioi 0) := by
    have := Spectrum.continuous_p
    unfold HawkingRadiation.weight
    fun_prop (disch := intro x hx; exact (pow_pos hx _).ne')
  apply Integrable.mono' ((weight_moment n).add hi) (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := hx
  have := weight_pos hp
  rw [norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply,HawkingRadiation.weight,pow_succ]
  field_simp
  linarith only [Spectrum.p_le hp]

private theorem cap_moment (B : ℝ) (l n : ℕ) :
    IntegrableOn (fun x => cap B x^l * (x^n*((1+1/x^2)*HawkingRadiation.weight x))) (Ioi 0) := by
  induction l generalizing n with
  | zero => simpa only [pow_zero,one_mul] using pole_moment n
  | succ l ih =>
    refine (((ih n).add (ih (n+1))).const_mul B).congr ?_
    filter_upwards with x
    simp only [Pi.add_apply,pow_succ,cap]
    ring

theorem envelope_integrable (B : ℝ) : IntegrableOn (envelope B) (Ioi 0) := by
  have hi : IntegrableOn (fun k => exp (k/3)*HawkingRadiation.weight k) (Ioi 0) := by
    have hc : Continuous (fun k => exp (k/3)*HawkingRadiation.weight k) := by
      have := Spectrum.continuous_p
      unfold HawkingRadiation.weight
      fun_prop
    apply Integrable.mono' (((gamma_half 3).add (gamma_half 2)).const_mul (15/π^4))
      hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have := weight_pos hk
    rw [norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply,HawkingRadiation.weight]
    have he : exp (-(2/3)*k) = exp (k/3)*exp (-k) := by rw [← exp_add]; congr 1; ring
    rw [he]
    field_simp
    linarith only [Spectrum.p_le hk]
  refine (((cap_moment B 40 0).const_mul (10^6)).add (hi.const_mul (7*B^5))).congr ?_
  filter_upwards with k
  simp only [Pi.add_apply,envelope,majorant,pow_zero,one_mul]
  ring

theorem high_exp (ht : 0 < t) (hk : 6*scaleLog t ≤ k) :
    1 ≤ exp (k/3)*t^2 := by
  have hh : -(log t + log t) ≤ k/3 := by
    rw [scaleLog,one_div,log_inv] at hk
    linarith only [hk]
  have hw := exp_le_exp.mpr hh
  rw [exp_neg,exp_add,exp_log ht] at hw
  rw [← sq,← one_div,div_le_iff₀ (by positivity)] at hw
  exact hw

end HawkingRadiation.Inner
