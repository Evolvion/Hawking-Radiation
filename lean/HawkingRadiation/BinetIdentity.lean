import HawkingRadiation.BinetError
import HawkingRadiation.BinetPair
import HawkingRadiation.RetainedLoss

/-! Identification of the normalized Planck average of the cosine series
with the logarithmic moment and the symmetrized Binet correction. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped Topology

private lemma third_int : IntegrableOn (fun a => a^3*occupation a) (Ioi 0) := by
  by_contra hn
  have he := planck_third
  rw [integral_undef hn] at he
  norm_num at he

private lemma fifth_int : IntegrableOn (fun a => a^5*occupation a) (Ioi 0) := by
  by_contra hn
  have he := planck_fifth
  rw [integral_undef hn] at he
  norm_num at he

private def L (a : ℝ) := a^5*occupation a*(log a + eulerMascheroniConstant)
private def D (a : ℝ) := a^5*occupation a*cosineSeries a
private def E (ε a : ℝ) := a^5*occupation a*abelBinet ε a
private def G (a : ℝ) := a^3*occupation a + a^5*occupation a*(π^2/6)

private lemma L_int : IntegrableOn L (Ioi 0) := by
  unfold L
  simp_rw [mul_add (_ * occupation _) (log _)]
  exact planck_log_integrable.add (fifth_int.mul_const _)

private lemma G_int : IntegrableOn G (Ioi 0) :=
  third_int.add (fifth_int.mul_const _)

private lemma majorize {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) :
    ∀ᵐ a ∂volume.restrict (Ioi 0), ‖D a - L a - E ε a‖ ≤ ε*G a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 < a := ha
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*π*a))
  have hp : 0 < a^5*occupation a := by unfold occupation; positivity
  unfold D L E G
  rw [← mul_sub, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (abelBinet_error hε h₁ ha') hp.le).trans_eq (by field_simp)

private lemma D_int : IntegrableOn D (Ioi 0) := by
  have hd : Measurable D := by
    have hc : Measurable cosineSeries := by
      unfold cosineSeries
      exact Measurable.tsum (fun _ => by fun_prop)
    unfold D occupation
    fun_prop
  have hi : IntegrableOn (E 1) (Ioi 0) := abelBinet_weighted_int zero_lt_one
  have hh : IntegrableOn (fun a => D a - L a - E 1 a) (Ioi 0) :=
    (G_int.const_mul (1:ℝ)).mono'
      ((hd.aestronglyMeasurable.sub L_int.aestronglyMeasurable).sub
        hi.aestronglyMeasurable) (majorize zero_lt_one le_rfl)
  refine ((hh.add hi).add L_int).congr ?_
  filter_upwards with a
  simp

private lemma integral_error {ε : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) :
    |(∫ a in Ioi 0, D a) - (∫ a in Ioi 0, L a) -
      (∫ p, binetKernel p.1 p.2 ε ∂binetMeasure.prod binetMeasure)| ≤
        ε*(∫ a in Ioi 0, G a) := by
  have he := norm_integral_le_of_norm_le (G_int.const_mul ε) (majorize hε h₁)
  have hi : IntegrableOn (E ε) (Ioi 0) := abelBinet_weighted_int hε
  have hs := integral_sub (D_int.sub L_int) hi
  simp only [Pi.sub_apply] at hs
  rw [Real.norm_eq_abs, hs, integral_sub D_int L_int, integral_const_mul] at he
  unfold E at he
  rwa [abelBinet_product hε] at he

/-- The regulator limit recovers the *actual* cosine series. -/
theorem cosineSeries_binet :
    (∫ a in Ioi 0, a^5*occupation a*cosineSeries a) /
      (∫ a in Ioi 0, a^3*occupation a) = dZero + 1/12 := by
  let c := ∫ a in Ioi 0, a^3*occupation a
  let S := (∫ a in Ioi 0, D a) - ∫ a in Ioi 0, L a
  let B (ε : ℝ) := ∫ p, binetKernel p.1 p.2 ε ∂binetMeasure.prod binetMeasure
  have ht : Tendsto B (𝓝[>] 0) (𝓝 S) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hg : Tendsto (fun ε => ε*(∫ a in Ioi 0, G a)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul, id_eq] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))).mul_const (∫ a in Ioi 0, G a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with ε hε h₁
    rw [Real.dist_eq, abs_sub_comm]
    exact integral_error hε h₁.le
  have hh : S / c = 1/12 := tendsto_nhds_unique (ht.div_const c)
    (planck_binet_correction.mono_left nhdsWithin_le_nhds)
  unfold S c L D at hh
  rw [sub_div, logMoment] at hh
  linarith

/-- Equation (binet) in the dimensionless frequency variable. -/
theorem average_cosineSeries :
    average (fun a => a^2*cosineSeries a) = dZero + 1/12 := by
  unfold average
  rw [← cosineSeries_binet]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => by ring)

private lemma scale (a : ℝ) :
    (2*π*a/(2*π))^2*cosineSeries (2*π*a/(2*π))*weight (2*π*a) =
      (240/(2*π)) * D a := by
  rw [mul_div_cancel_left₀ a (by positivity)]
  unfold weight Spectrum.p D occupation
  field_simp
  ring

theorem planck_cosineSeries_integrable :
    IntegrableOn (fun k => (k/(2*π))^2*cosineSeries (k/(2*π))*weight k) (Ioi 0) := by
  have hi := integrableOn_Ioi_comp_mul_left_iff
    (fun k => (k/(2*π))^2*cosineSeries (k/(2*π))*weight k) 0 (by positivity : 0 < 2*π)
  simp_rw [scale, mul_zero] at hi
  exact hi.mp (D_int.const_mul _)

/-- The normalized average in the unscaled momentum variable. -/
theorem planck_cosineSeries :
    (∫ k in Ioi 0, (k/(2*π))^2*cosineSeries (k/(2*π))*weight k) = dZero + 1/12 := by
  have he := integral_comp_mul_left_Ioi'
    (fun k => (k/(2*π))^2*cosineSeries (k/(2*π))*weight k) 0 (by positivity : 0 < 2*π)
  simp_rw [scale, mul_zero, smul_eq_mul, integral_const_mul] at he
  rw [← he, ← cosineSeries_binet, planck_third]
  unfold D
  field_simp

theorem planck_cosineTransform :
    (∫ k in Ioi 0, (k/(2*π))^2*
      (∫ t in Ioi 0, (1-cos (k/(2*π)*t))/(exp t-1))*weight k) = dZero + 1/12 := by
  simp_rw [cosine_transform, planck_cosineSeries]

end HawkingRadiation.Finite
