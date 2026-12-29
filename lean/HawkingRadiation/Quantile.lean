import HawkingRadiation.Spectrum
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Planck quantile widths

We use the unnormalized Planck function `p`. The two factors of its integral
cancel in the quantile response, so neither the computation of ζ(4) nor that
of ζ(5) is needed here. All moments and improper integrals below are actual
Lebesgue integrals.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace HawkingRadiation.Spectrum

theorem continuous_p : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    apply continuousWithinAt_compl_self.mp
    have d : Tendsto (fun t : ℝ => t⁻¹ * (exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have e : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({0} : Set ℝ)ᶜ) (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))).pow 2
    have h := e.div d one_ne_zero
    change Tendsto p (𝓝[≠] 0) (𝓝 (p 0))
    rw [show p 0 = 0 / 1 by simp [p]]
    apply h.congr'
    filter_upwards with t
    simp only [Pi.div_apply, p, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  · have h : exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
    exact (continuousAt_id.pow 3).div (Real.continuous_exp.continuousAt.sub continuousAt_const) h

/-- At the origin one power of k offsets the zero in the denominator.
At infinity, both terms in this upper bound have Gamma integrals. -/
theorem p_le {k : ℝ} (hk : 0 < k) :
    p k ≤ exp (-k) * (k ^ 3 + k ^ 2) := by
  have he := exp_sub_one_pos hk
  have h := add_one_lt_exp hk.ne'
  rw [p, exp_neg]
  field_simp
  nlinarith

theorem gamma_int (n : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-x) * x ^ n) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    (Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity))

theorem integrable_moment (n : ℕ) :
    IntegrableOn (fun x => x ^ n * p x) (Ioi 0) := by
  have h := (gamma_int (n + 3)).add (gamma_int (n + 2))
  refine Integrable.mono' h ((continuous_id.pow n).mul continuous_p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hx' n) (p_pos hx'))]
  simp only [Pi.add_apply, pow_add]
  exact (mul_le_mul_of_nonneg_left (p_le hx') (pow_nonneg hx'.le n)).trans_eq (by ring)

theorem integrable_p : IntegrableOn p (Ioi 0) := by simpa using integrable_moment 0

def mass : ℝ := ∫ k in Ioi 0, p k

theorem mass_pos : 0 < mass := by
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using (p_pos hk).le
  apply (integral_pos_iff_support_of_nonneg_ae hp integrable_p).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support p from
      fun _ h => (p_pos h).ne')]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

/-- The factor on the boundary of the integration-by-parts identity. -/
def flux (x : ℝ) : ℝ := x * p x

theorem continuous_flux : Continuous flux := continuous_id.mul continuous_p

theorem flux_pos {x : ℝ} (hx : 0 < x) : 0 < flux x := mul_pos hx (p_pos hx)

theorem hasDerivAt_flux {x : ℝ} (hx : 0 < x) :
    HasDerivAt flux ((4 - q x) * p x) x := by
  have he := (exp_sub_one_pos hx).ne'
  have d := Real.hasDerivAt_exp x
  refine ((hasDerivAt_id' x).mul (((hasDerivAt_id' x).pow 3).fun_div
    (d.sub_const 1) he)).congr_deriv ?_
  unfold q p
  simp only [Pi.pow_apply, Nat.reduceSub]
  field_simp
  ring

theorem flux_tendsto : Tendsto flux atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using (flux_pos hx).le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact (mul_le_mul_of_nonneg_left (p_le hx) hx.le).trans_eq (by ring)

/-- Mean of a statistic under the normalized positive-frequency Planck law. -/
def average (w : ℝ → ℝ) : ℝ := (∫ k in Ioi 0, w k * p k) / mass

/-- Cumulative centered statistic, with sign chosen to be positive
for increasing statistics. -/
def centered (w : ℝ → ℝ) (x : ℝ) : ℝ := ∫ k in (0 : ℝ)..x, (average w - w k) * p k

theorem continuous_centered {w : ℝ → ℝ} (hw : Continuous w) : Continuous (centered w) :=
  intervalIntegral.continuous_primitive
    ((continuous_const.sub hw).mul continuous_p |>.intervalIntegrable) 0

theorem hasDerivAt_centered {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    HasDerivAt (centered w) ((average w - w x) * p x) x := by
  have h : Continuous (fun k => (average w - w k) * p k) :=
    (continuous_const.sub hw).mul continuous_p
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem centered_tendsto {w : ℝ → ℝ} (hi : IntegrableOn (fun x => w x * p x) (Ioi 0)) :
    Tendsto (centered w) atTop (𝓝 0) := by
  have h₁ := Integrable.const_mul integrable_p (average w)
  have he : (fun k => (average w - w k) * p k) =
      fun k => average w * p k - w k * p k := funext fun _ => sub_mul _ _ _
  have h₂ : IntegrableOn (fun k => (average w - w k) * p k) (Ioi 0) := by
    rw [he]
    exact h₁.sub hi
  have hz : (∫ k in Ioi 0, (average w - w k) * p k) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub h₁ hi, integral_const_mul, average, ← mass, div_mul_cancel₀ _ mass_pos.ne',
      sub_self]
  rw [← hz]
  exact intervalIntegral_tendsto_integral_Ioi 0 h₂ tendsto_id

theorem centered_pos {w : ℝ → ℝ} (hw : Continuous w) (hm : StrictMonoOn w (Ioi 0))
    (hi : IntegrableOn (fun x => w x * p x) (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    0 < centered w x := by
  rcases le_or_gt (w x) (average w) with h | h
  · have hm' : StrictMonoOn (centered w) (Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) (continuous_centered hw).continuousOn
      intro y hy
      rw [interior_Icc, mem_Ioo] at hy
      rw [(hasDerivAt_centered hw y).deriv]
      exact mul_pos (sub_pos.mpr ((hm hy.1 hx hy.2).trans_le h)) (p_pos hy.1)
    have h' := hm' (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
    simpa [centered] using h'
  · have hm' : StrictAntiOn (centered w) (Ici x) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici x) (continuous_centered hw).continuousOn
      intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      rw [(hasDerivAt_centered hw y).deriv]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (h.trans (hm hx (hx.trans hy) hy)))
        (p_pos (hx.trans hy))
    have h₁ : x < x + 1 := by linarith
    have h₂ : 0 ≤ centered w (x + 1) := by
      apply le_of_tendsto (centered_tendsto hi)
      filter_upwards [eventually_gt_atTop (x + 1)] with y hy
      exact (hm' h₁.le (h₁.trans hy).le hy).le
    exact h₂.trans_lt (hm' (le_refl x) h₁.le h₁)

def momentRatio (w : ℝ → ℝ) (x : ℝ) : ℝ := centered w x / flux x

def residual (w : ℝ → ℝ) (a x : ℝ) : ℝ := average w - w x - a * (4 - q x)

theorem hasDerivAt_momentRatio {w : ℝ → ℝ} (hw : Continuous w) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (momentRatio w) (residual w (momentRatio w x) x / x) x := by
  refine ((hasDerivAt_centered hw x).fun_div (hasDerivAt_flux hx)
    (flux_pos hx).ne').congr_deriv ?_
  have hp := p_pos hx
  unfold residual momentRatio flux
  field_simp

/-- Two applications of Rolle's theorem, compactifying the right-hand
interval by inversion. This avoids sign claims about improper integrands. -/
theorem residual_zeros {w : ℝ → ℝ} (hw : Continuous w)
    (hi : IntegrableOn (fun x => w x * p x) (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ∃ y z, 0 < y ∧ y < x ∧ x < z ∧ residual w (momentRatio w x) y = 0 ∧
      residual w (momentRatio w x) z = 0 := by
  let a := momentRatio w x
  let G (u : ℝ) := centered w u - a * flux u
  let G' (u : ℝ) := residual w a u * p u
  have hc : Continuous G :=
    (continuous_centered hw).sub (continuous_const.mul continuous_flux)
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt G (G' u) u := by
    refine ((hasDerivAt_centered hw u).sub
      ((hasDerivAt_flux hu).const_mul a)).congr_deriv ?_
    unfold G' residual
    ring
  have h₀ : G 0 = 0 := by simp [G, centered, flux]
  have hx₀ : G x = 0 := by
    rw [show G x = centered w x - centered w x / flux x * flux x from rfl,
      div_mul_cancel₀ _ (flux_pos hx).ne', sub_self]
  have ht : Tendsto G atTop (𝓝 0) := by
    have h := (centered_tendsto hi).sub (flux_tendsto.const_mul a)
    rw [mul_zero, sub_zero] at h
    exact h
  obtain ⟨y, hy, hy₀⟩ := exists_hasDerivAt_eq_zero (f' := G') hx hc.continuousOn
    (h₀.trans hx₀.symm) (fun u hu => hd u hu.1)
  have hv : 0 < x⁻¹ := inv_pos.mpr hx
  have he : Tendsto (G ∘ fun u : ℝ => u⁻¹) (𝓝[<] x⁻¹) (𝓝 0) := by
    have h := (hc.continuousAt (x := (x⁻¹)⁻¹)).tendsto.comp
      ((hasDerivAt_inv hv.ne').continuousAt.tendsto)
    rw [inv_inv, hx₀] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨z, hz, hz₀⟩ := exists_hasDerivAt_eq_zero'
    (f' := fun u => G' u⁻¹ * (-(u ^ 2)⁻¹)) hv (ht.comp tendsto_inv_nhdsGT_zero) he
    (fun u hu => (hd u⁻¹ (inv_pos.mpr hu.1)).comp u (hasDerivAt_inv hu.1.ne'))
  have hxz : x < z⁻¹ := by
    simpa using (one_div_lt_one_div_of_lt hz.1 hz.2)
  have hne : -(z ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hz.1.ne'))
  refine ⟨y, z⁻¹, hy.1, hy.2, hxz, ?_, ?_⟩
  · exact (mul_eq_zero.mp hy₀).resolve_right (p_pos hy.1).ne'
  · exact (mul_eq_zero.mp ((mul_eq_zero.mp hz₀).resolve_right hne)).resolve_right
      (p_pos (hx.trans hxz)).ne'

/-- The mean scaled energy. -/
def mean : ℝ := average id

/-- The first-order quantile response in the spectral width formula. -/
def R : ℝ → ℝ := momentRatio id

theorem R_eq (x : ℝ) :
    R x = (∫ k in (0 : ℝ)..x, (mean - k) * p k) / (x * p x) := rfl

theorem R_pos {x : ℝ} (hx : 0 < x) : 0 < R x := by
  exact div_pos (centered_pos continuous_id (strictMono_id.strictMonoOn _)
    (by simpa using integrable_moment 1) hx) (flux_pos hx)

theorem R_deriv_neg {x : ℝ} (hx : 0 < x) : deriv R x < 0 := by
  obtain ⟨y, z, hy, hyx, hxz, hy₀, hz₀⟩ := residual_zeros continuous_id
    (by simpa using integrable_moment 1) hx
  have hs := q_strictConvexOn.slope_strict_mono_adjacent hy (hx.trans hxz) hyx hxz
  have hF {u v : ℝ} (h : u < v) :
      (residual id (R x) v - residual id (R x) u) / (v - u) =
      R x * ((q v - q u) / (v - u)) - 1 := by
    have hne := (sub_pos.mpr h).ne'
    unfold residual
    simp only [id_eq]
    field_simp
    ring
  have hs' := sub_lt_sub_right (mul_lt_mul_of_pos_left hs (R_pos hx)) 1
  rw [← hF hyx, ← hF hxz, show residual id (R x) y = 0 from hy₀,
    show residual id (R x) z = 0 from hz₀] at hs'
  have hf : residual id (R x) x < 0 := by
    by_contra! h
    exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr hxz.le)).trans
      (div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hyx.le)))) hs'
  rw [R, (hasDerivAt_momentRatio continuous_id hx).deriv]
  exact div_neg_of_neg_of_pos hf hx

theorem R_strictAntiOn : StrictAntiOn R (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun _ hx => (hasDerivAt_momentRatio continuous_id hx).continuousAt.continuousWithinAt
  · exact fun _ hx => R_deriv_neg (interior_subset hx)

/-- Coefficient of τ in the fractional shift of a fixed quantile. -/
def quantileSlope (μ A x : ℝ) : ℝ := 1 / A - delta μ A * R x

/-- Coefficient of τ in the fractional change of a quantile ratio. -/
def widthSlope (μ A x y : ℝ) : ℝ := quantileSlope μ A y - quantileSlope μ A x

theorem widthSlope_eq (μ A x y : ℝ) :
    widthSlope μ A x y = delta μ A * (R x - R y) := by
  unfold widthSlope quantileSlope
  ring

theorem widthSlope_pos {μ A x y : ℝ} (h : μ < 2 / A) (hx : 0 < x) (hxy : x < y) :
    0 < widthSlope μ A x y := by
  rw [widthSlope_eq]
  exact mul_pos (div_pos (sub_pos.mpr h) (by norm_num))
    (sub_pos.mpr (R_strictAntiOn hx (hx.trans hxy) hxy))

theorem widthSlope_RN (x y : ℝ) : widthSlope 2 1 x y = 0 := by
  rw [widthSlope_eq, delta]
  norm_num

theorem q_tendsto_zero_right : Tendsto q (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun k : ℝ => k + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))).add_const 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    have hb := b_pos hp
    unfold b at hb
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    have hb := b_lt_half hp
    unfold b at hb
    linarith

theorem R_tendsto_zero_right : Tendsto R (𝓝[>] 0) (𝓝 (mean / 3)) := by
  have hf : Tendsto (centered id) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_centered continuous_id).continuousAt (x := 0)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [ContinuousAt, centered] using h)
  have hg : Tendsto flux (𝓝[>] 0) (𝓝 0) := by
    have h := continuous_flux.continuousAt (x := 0)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [ContinuousAt, flux] using h)
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun k => (mean - k) * p k) (g' := fun k => (4 - q k) * p k)
    (Eventually.of_forall (hasDerivAt_centered continuous_id))
    (Eventually.mono self_mem_nhdsWithin (fun _ hx => hasDerivAt_flux hx)) ?_ hf hg ?_
  · filter_upwards [self_mem_nhdsWithin, q_tendsto_zero_right.eventually_lt_const
      (show (1 : ℝ) < 4 by norm_num)] with k hk hq
    exact (mul_pos (sub_pos.mpr hq) (p_pos hk)).ne'
  · have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0))).const_sub mean
    have hl := h.div (q_tendsto_zero_right.const_sub 4) (by norm_num)
    norm_num at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact (mul_div_mul_right _ _ (p_pos hk).ne').symm

theorem R_tendsto_atTop : Tendsto R atTop (𝓝 1) := by
  refine HasDerivAt.lhopital_zero_atTop
    (f := centered id) (g := flux)
    (f' := fun k => (mean - k) * p k) (g' := fun k => (4 - q k) * p k)
    (Eventually.of_forall (hasDerivAt_centered continuous_id))
    (Eventually.mono (eventually_gt_atTop 0) (fun _ hx => hasDerivAt_flux hx)) ?_
    (centered_tendsto (by simpa using integrable_moment 1)) flux_tendsto ?_
  · filter_upwards [eventually_gt_atTop 8] with k hk
    have hp : 0 < k := by linarith
    have hb := b_pos hp
    unfold b at hb
    exact mul_ne_zero (show 4 - q k ≠ 0 by linarith) (p_pos hp).ne'
  · have hq : Tendsto (fun k => q k / k) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)) |>.div
        (Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1) (by norm_num)
      norm_num at h
      apply h.congr'
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [q_eq hk, div_right_comm, div_self hk.ne']
      simp only [Pi.div_apply]
    have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hn := (hi.const_mul mean).sub_const 1
    have hd := (hi.const_mul 4).sub hq
    have h := hn.div hd (by norm_num)
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Pi.div_apply]
    rw [mul_div_mul_right _ _ (p_pos hk).ne']
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [← sub_div, ← div_self hk.ne' (a := k)]
    field_simp

theorem R_bounds {x : ℝ} (hx : 0 < x) : 1 < R x ∧ R x < mean / 3 := by
  have h₁ : x < x + 1 := by linarith
  have h₂ : x / 2 < x := half_lt_self hx
  constructor
  · refine lt_of_le_of_lt ?_ (R_strictAntiOn hx (hx.trans h₁) h₁)
    apply le_of_tendsto R_tendsto_atTop
    filter_upwards [eventually_gt_atTop (x + 1)] with y hy
    exact (R_strictAntiOn (hx.trans h₁) ((hx.trans h₁).trans hy) hy).le
  · refine lt_of_lt_of_le (R_strictAntiOn (half_pos hx) hx h₂) ?_
    apply ge_of_tendsto R_tendsto_zero_right
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with y hy
    exact (R_strictAntiOn hy.1 (half_pos hx) hy.2).le

end HawkingRadiation.Spectrum
