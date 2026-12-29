import HawkingRadiation.DensityKernel

/-! # Integrating the three explicit error envelopes -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {u v s δ C D : ℝ}

private def early (δ C D s : ℝ) := δ / s + C + D/√s
private def late (δ C D s : ℝ) := (δ+C+D) / s^2

private theorem early_eq (hs : 0 < s) (hs' : s ≤ 1) :
    bound δ C D s = early δ C D s := by
  have hh : s^2 ≤ 1 := by nlinarith
  have hp := sqrt_pos_of_pos hs
  rw [bound,weight,min_eq_right hh,early]
  field_simp
  linarith only [congrArg (fun x : ℝ => D*x) (sq_sqrt hs.le)]

private theorem late_le (hs : 1 ≤ s) (hd : 0 ≤ δ) (hD : 0 ≤ D) :
    bound δ C D s ≤ late δ C D s := by
  have hh : 1 ≤ s^2 := by nlinarith
  have hp := zero_lt_one.trans_le hs
  rw [bound,weight,min_eq_left hh,one_mul,late]
  have hw : √s ≤ s := le_of_sq_le_sq (by rw [sq_sqrt hp.le]; nlinarith) hp.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hd,mul_le_mul_of_nonneg_left hw hD]

private theorem integral_early (hu : 0 < u) (hu' : u ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    IntegrableOn (early δ C D) (Ioc u 1) ∧
    (∫ x in Ioc u 1, early δ C D x) ≤ -δ*log u + C + 2*D := by
  let F (x : ℝ) := δ*log x + C*x + 2*D*√x
  have hh (x : ℝ) (hx : x ∈ uIcc u 1) : 0 < x := by
    rw [uIcc_of_le hu'] at hx
    exact hu.trans_le hx.1
  have hd (x : ℝ) (hx : x ∈ uIcc u 1) : HasDerivAt F (early δ C D x) x := by
    have hx' := hh x hx
    have hi := hasDerivAt_id' x
    apply ((((hi.log hx'.ne').const_mul δ).fun_add (hi.const_mul C)).fun_add
      ((hi.sqrt hx'.ne').const_mul (2*D))).congr_deriv
    unfold early
    field_simp
  have hc : ContinuousOn (early δ C D) (uIcc u 1) := by
    intro x hx
    have hp := hh x hx
    unfold early
    fun_prop (disch := positivity)
  have hi := hc.intervalIntegrable (μ := volume)
  refine ⟨hi.1, ?_⟩
  rw [← intervalIntegral.integral_of_le hu',intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [F,log_one,sqrt_one,mul_one,mul_zero,zero_add]
  linarith only [mul_nonneg hC hu.le,mul_nonneg hD (sqrt_nonneg u)]

private theorem integral_late_one :
    (∫ x in Ioi (1:ℝ), 1/x^2) = 1 := by
  have hh : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hd (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) :
      HasDerivAt (fun z : ℝ => -z⁻¹) (1/x^2) x := by
    have hp : 0 < x := zero_lt_one.trans hx
    apply ((hasDerivAt_inv hp.ne').neg).congr_deriv
    field_simp
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_inv (show (1:ℝ) ≠ 0 by norm_num)).neg.continuousAt.continuousWithinAt)
    hd (fun _ _ => by positivity) hh

private theorem integral_late (δ C D : ℝ) :
    IntegrableOn (late δ C D) (Ioi 1) ∧
    (∫ x in Ioi 1, late δ C D x) = δ+C+D := by
  have hh : IntegrableOn (fun x : ℝ => 1/x^2) (Ioi 1) :=
    Integrable.of_integral_ne_zero (by rw [integral_late_one]; norm_num)
  rw [show late δ C D = (fun x : ℝ => (δ+C+D)*(1/x^2)) by funext x; unfold late; ring]
  exact ⟨hh.const_mul _, by rw [integral_const_mul,integral_late_one,mul_one]⟩

theorem integrate_bound {F : ℝ → ℝ} {K : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hK : 0 ≤ K)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm : AEMeasurable F (volume.restrict (Ioi u)))
    (hf : ∀ s ≥ u, 0 ≤ F s ∧ F s ≤ K * bound δ C D s) :
    IntegrableOn F (Ioi u) ∧ (∫ s in Ioi u, F s) ≤ K * (δ*(1-log u)+2*C+3*D) := by
  obtain ⟨hl,hl'⟩ := integral_early (δ := δ) hu hu' hC hD
  obtain ⟨hr,hr'⟩ := integral_late δ C D
  have h₁ (x : ℝ) (hx : x ∈ Ioc u 1) : F x ≤ K * early δ C D x := by
    rw [← early_eq (hu.trans hx.1) hx.2]
    exact (hf x hx.1.le).2
  have h₂ (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : F x ≤ K * late δ C D x :=
    (hf x (hu'.trans (le_of_lt hx))).2.trans
      (mul_le_mul_of_nonneg_left (late_le (le_of_lt hx) hδ hD) hK)
  have hlF : IntegrableOn F (Ioc u 1) := by
    apply Integrable.mono' (hl.const_mul K)
      ((hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (hf x hx.1.le).1]
    exact h₁ x hx
  have hrF : IntegrableOn F (Ioi 1) := by
    apply Integrable.mono' (hr.const_mul K)
      ((hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hu') le_rfl)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hf x (hu'.trans (le_of_lt hx))).1]
    exact h₂ x hx
  have hL := setIntegral_mono_on hlF (hl.const_mul K) measurableSet_Ioc h₁
  have hR := setIntegral_mono_on hrF (hr.const_mul K) measurableSet_Ioi h₂
  rw [integral_const_mul] at hL
  rw [integral_const_mul,hr'] at hR
  rw [← Ioc_union_Ioi_eq_Ioi hu', setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hlF hrF]
  exact ⟨integrableOn_union.mpr ⟨hlF,hrF⟩,by
    linarith only [hL,hR,mul_le_mul_of_nonneg_left hl' hK]⟩

variable {e f : Exterior} {t a ε M m γ : ℝ} {r R : ℝ → ℝ}

theorem Core.measurable (h : Core e t u r) (hs : u ≤ s) :
    AEMeasurable (speed e t r) (volume.restrict (Ioi s)) := by
  have hc : ContinuousOn r (Ioi s) := h.cont.mono (fun _ hx => hs.trans (le_of_lt hx))
  have hr (x : ℝ) (hx : x ∈ Ioi s) := (h.region x (hs.trans (le_of_lt hx))).1
  have hd : ContinuousOn (fun x => e.Dcore (r x)) (Ioi s) := fun x hx =>
    (e.dDcore (hr x hx)).continuousAt.comp_continuousWithinAt (hc x hx)
  have ha : ContinuousOn (fun x => e.A (r x)) (Ioi s) := fun x hx =>
    (e.dA (hr x hx)).continuousAt.comp_continuousWithinAt (hc x hx)
  have hj : AEMeasurable (jac r) (volume.restrict (Ioi s)) :=
    by
      have hh := hc.aemeasurable (μ := volume) measurableSet_Ioi
      have hk : Measurable (fun x : ℝ => if x ≤ 1 then 1 else 1 / (hh.mk r x)^2) :=
        Measurable.ite measurableSet_Iic measurable_const
          (measurable_const.div (hh.measurable_mk.pow_const 2))
      apply hk.aemeasurable.congr
      filter_upwards [hh.ae_eq_mk] with x hx
      simp only [jac,hx]
  exact (hj.mul (hd.aemeasurable measurableSet_Ioi)).div
    (aemeasurable_const.mul (ha.aemeasurable measurableSet_Ioi))

/-- Explicit finite bound. Both the temperature and every error term
are kept visible so no interchange of two small-parameter limits is needed. -/
theorem finite (h : Core e t u r) (g : Core f t v R) (hf : Charged f)
    (ha : 0 < a) (ha' : a ≤ alpha e)
    (hM : 2 ≤ M) (h₀ : y e (101/100) ≤ M*u)
    (hm : 0 < m) (hm' : m ≤ 1/2) (hm₀ : m*v ≤ y f (101/100))
    (hε : 0 < ε) (hε' : ε*t ≤ 1)
    (hg : 0 ≤ γ) (hj : ∀ x ≥ 1, |jac r x - jac R x| ≤ γ*t)
    (hδ : 0 ≤ δ) (hd : y e (101/100)-u - (y f (101/100)-v) ≤ δ*t) :
    deficit (max u v) (alpha f / alpha e) (speed e t r) (speed f t R) ≤
      constant a m*t^2 * (δ*(1-log (max u v)) + 2*(63*ε+2*γ) +
        3*(√M*fund e t (1+63*ε*t) (1+ε*t) (101/100))) := by
  have ht := h.pos
  have hM' : 0 < M := by linarith
  have hb : 1 < 1+ε*t := by linarith [mul_pos hε ht]
  have hc : (1+ε*t)^6 ≤ 1+63*ε*t :=
    (pow_six hb.le (by linarith)).trans (by linarith)
  have hF := fund_nonneg e t hb hc (show (1:ℝ) < 101/100 by norm_num)
  have hw : Measurable weight := measurable_const.min (measurable_id'.pow_const 2)
  have hμ : AEMeasurable (fun s => weight s *
      max (alpha f / alpha e * speed f t R s - speed e t r s) 0)
      (volume.restrict (Ioi (max u v))) :=
    hw.aemeasurable.mul (((aemeasurable_const.mul (g.measurable (le_max_right _ _))).sub
      (h.measurable (le_max_left _ _))).max aemeasurable_const)
  have hk := constant_pos ha hm
  exact (integrate_bound (h.start.1.trans_le (le_max_left _ _)) (max_le h.start.2 g.start.2)
    (mul_nonneg hk.le (sq_nonneg t)) hδ (show 0 ≤ 63*ε+2*γ by positivity)
    (mul_nonneg (sqrt_nonneg M) hF) hμ (fun s hs =>
      ⟨mul_nonneg (core_weight_nonneg s) (le_max_right _ _),
       core_pointwise h g hf ha ha' hM h₀ hm hm' hm₀ hε hε' hg hj hδ hd hs⟩)).2

end HawkingRadiation.Density
