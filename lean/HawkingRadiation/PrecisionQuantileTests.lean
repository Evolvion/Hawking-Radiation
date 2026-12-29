import HawkingRadiation.PrecisionQuantileTail
import HawkingRadiation.PrecisionThermal

/-! # From certified tails to quantile and response tests -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Quartile

variable {x u : ℝ}

lemma zeroth (hx : 0 ≤ x) : tail 0 x = mass - base x := by
  rw [base,← intervalIntegral.integral_Ioi_sub_Ioi integrable_p hx,mass,sub_sub_cancel]
  simp [tail]

lemma centered_tail (j : ℕ) (hx : 0 ≤ x) :
    centered (fun k => k^j) x = tail j x - average (fun k => k^j)*tail 0 x := by
  let m := average (fun k => k^j)
  have hc : Continuous (fun k : ℝ => k^j*p k) := (continuous_id.pow j).mul continuous_p
  unfold centered
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub
    ((continuous_p.const_mul _).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,← intervalIntegral.integral_Ioi_sub_Ioi integrable_p hx,
    ← intervalIntegral.integral_Ioi_sub_Ioi (integrable_moment j) hx]
  have he : m * mass = ∫ k in Ioi 0, k^j*p k := div_mul_cancel₀ _ mass_pos.ne'
  change m * (mass - _) - (_ - tail j x) = tail j x - m*tail 0 x
  rw [← he,mul_sub]
  simp only [tail,pow_zero,one_mul]
  ring

lemma first_identity (hx : 0 ≤ x) :
    R x = (tail 1 x-mean*tail 0 x)/flux x := by
  have he := centered_tail 1 hx
  simp only [pow_one] at he
  exact congrArg (· / flux x) he

lemma second_identity (hx : 0 ≤ x) :
    R2 x = (tail 2 x-meanSquare*tail 0 x)/(flux x*meanSquare) := by
  rw [R2,momentRatio,div_div]
  exact congrArg (· / (flux x*meanSquare)) (centered_tail 2 hx)

lemma first_sign (hx : 0 < x) : mean*tail 0 x ≤ tail 1 x := by
  have hh := R_pos hx
  rw [first_identity hx.le] at hh
  rw [lt_div_iff₀ (flux_pos hx),zero_mul,sub_pos] at hh
  exact hh.le

lemma second_sign (hx : 0 < x) : meanSquare*tail 0 x ≤ tail 2 x := by
  have hh := R2_pos hx
  rw [second_identity hx.le] at hh
  rw [lt_div_iff₀ (mul_pos (flux_pos hx) meanSquare_pos),zero_mul,sub_pos] at hh
  exact hh.le

lemma first_mean : mean ∈ Icc 3.83222949612893960 3.83222949612893968 := by
  have hh : mean = 2*π*Finite.meanA := by
    rw [planck_mean,Finite.meanA,show Support.zetaFive = Finite.zetaFive by rfl]
    field_simp
    ring
  rw [hh]
  obtain ⟨hl,hu⟩ := Finite.meanA_interval
  constructor
  · have hh := mul_le_mul (mul_le_mul_of_nonneg_left pi_gt_d20.le (by norm_num : (0:ℝ) ≤ 2))
      hl (by norm_num) (by positivity)
    exact le_trans (by norm_num) hh
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left pi_lt_d20.le (by norm_num : (0:ℝ) ≤ 2))
    hu (by linarith) (by norm_num)
  exact le_trans hp (by norm_num)

lemma second_mean : meanSquare ∈ Icc 18.799246478265444988 18.799246478265444989 := by
  rw [planck_mean_square]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 2],
    by linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 2]⟩

lemma mass_interval : mass ∈ Icc 6.4939394022668291490 6.4939394022668291492 := by
  rw [planck_mass]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 4],
    by linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 4]⟩

theorem quantile_test {a b : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hl : (1-u)*mass ≤ tail 0 a) (hr : tail 0 b ≤ (1-u)*mass) :
    quantile u hu ∈ Icc a b := by
  rw [zeroth ha.le] at hl
  rw [zeroth hb.le] at hr
  obtain ⟨hp,he⟩ := quantile_spec hu
  exact ⟨(base_strictMono.le_iff_le ha.le hp.le).mp (by linarith),
    (base_strictMono.le_iff_le hp.le hb.le).mp (by linarith)⟩

end HawkingRadiation.Spectrum.Quartile
