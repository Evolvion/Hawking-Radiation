import HawkingRadiation.TraceComparison

/-! # One tangent and two endpoint tests for the entire high-temperature range -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

/-- A slightly sharper Planck tail is useful near unit temperature. -/
theorem planck_gain {y : ℝ} (hy : 5 ≤ y) :
    1.638 < ∫ k in Ioc 0 y, logPlanck k := by
  have ht (x : ℝ) (hx : x ∈ Ioi y) : logPlanck x ≤ (148/147)*exp (-x) := by
    have hu := exp_minus_five (hy.trans (le_of_lt hx))
    have hp := exp_pos (-x)
    have hc : 0 < 1-exp (-x) := by linarith
    unfold logPlanck
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hc)).trans ?_
    rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hc]
    nlinarith
  have h0 : 0 ≤ y := by linarith
  have hi : IntegrableOn (fun k => exp (-k)) (Ioi y) := by
    by_contra hn
    have hh := integral_exp_neg_Ioi y
    rw [integral_undef hn] at hh
    exact (exp_pos _).ne hh
  have hh := setIntegral_mono_on (logPlanck_integrable.mono_set (Ioi_subset_Ioi h0))
    (hi.const_mul (148/147)) measurableSet_Ioi ht
  rw [integral_const_mul, integral_exp_neg_Ioi] at hh
  rw [← intervalIntegral.integral_of_le h0,
    ← intervalIntegral.integral_Ioi_sub_Ioi logPlanck_integrable h0, integral_logPlanck]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159)
    ((by norm_num : (3.14159:ℝ) ≤ 3.14159265358979323846).trans pi_gt_d20.le) 2
  linarith only [hh,exp_minus_five hy,hp]

theorem exp_bound : exp 5.2 ≤ 181.28 := by
  have he : exp 5.2 ^ 5 = exp 1 ^ 26 := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
  rw [he]
  exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le _).trans (by norm_num)

private def residual (u : ℝ) :=
  60*((5.2*(5.2^2/2+1.638)+5.2+1)*u-5.2*π^2*(2+u)/3)-1.13*π^2*exp 5.2*u^3

private theorem endpoint {u : ℝ} (hu : 0 ≤ u)
    (h : 3.141593^2*(104*(2+u)+1.13*181.28*u^3) <
      60*(5.2*(5.2^2/2+1.638)+5.2+1)*u) : 0 < residual u := by
  have hp := pow_le_pow_left₀ pi_pos.le (pi_lt_d20.le.trans (by norm_num : (3.14159265358979323847:ℝ)
    ≤ 3.141593)) 2
  have hx : 104*(2+u)+1.13*exp 5.2*u^3 ≤ 104*(2+u)+1.13*181.28*u^3 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left exp_bound (by norm_num)) (by positivity))
  have hs := (mul_le_mul hp hx (by positivity) (by positivity)).trans_lt h
  unfold residual
  linarith only [hs]

theorem margin {u : ℝ} (hu : u ∈ Icc (0.65:ℝ) 1) :
    1.13 < 60/(π^2*u^2)*(exp (-5.2)*(5.2*(5.2^2/2+1.638-π^2*(2+u)/(3*u))+5.2+1)) := by
  have h₁ : 0 < residual 0.65 := endpoint (by norm_num) (by norm_num)
  have h₂ : 0 < residual 1 := endpoint (by norm_num) (by norm_num)
  have ha := sub_nonneg.mpr hu.1
  have hb := sub_nonneg.mpr hu.2
  have ht : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hc : 0 < (1-u)*residual 0.65+(u-0.65)*residual 1 := by
    rcases hu.2.eq_or_lt with h|h
    · rw [h]
      nlinarith only [h₂]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) h₁) (mul_nonneg ha h₂.le)
  have hd : (1-u)*residual 0.65+(u-0.65)*residual 1 ≤ 0.35*residual u := by
    rw [← sub_nonneg, show 0.35*residual u - ((1-u)*residual 0.65+(u-0.65)*residual 1) =
      1.13*π^2*exp 5.2*0.35*(u-0.65)*(1-u)*(1.65+u) by unfold residual; ring]
    positivity
  have hv := pos_of_mul_pos_right (hc.trans_le hd) (by norm_num)
  unfold residual at hv
  rw [exp_neg]
  field_simp
  linarith only [hv]

end HawkingRadiation.Uniform.Trace
