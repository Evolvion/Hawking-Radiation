import HawkingRadiation.HotEstimate
import HawkingRadiation.GaussianMoments

/-! Gaussian lower bound for the actual scalar luminosity. Only the cap
inequality, integrability, and positivity of the comparison transmission are
assumed. Neither the Gaussian threshold nor its Jensen step is an input. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

def cost (s : ℝ) (G : ℝ → ℝ) :=
  -(∫ k in Ioi 0, gauss s k * log (G k))

def threshold (s B : ℝ) :=
  W s*(log (W s/(4*B^2*(π^4/15))) + log s -
    eulerMascheroniConstant/2 - log 2 + 1/2) - s^2/2 + cubicMoment s

theorem luminosity_weight (D : ℝ → ℝ) :
    luminosity D = ∫ k in Ioi 0, D k*weight k := by
  have he (k : ℝ) : D k * weight k = D k*Spectrum.p k/Spectrum.mass := by
    rw [weight, planck_mass]
    ring
  simp_rw [he]
  rw [integral_div]
  rfl

private lemma cap_weight {D G B k : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hcap : G/(4*B^2*k^2) ≤ D) :
    f₀ k * G / (4*B^2*(π^4/15)) ≤ D*weight k := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcap (weight_pos hk).le)
  unfold f₀ weight Spectrum.p
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  field_simp

private def L (s B m : ℝ) (G : ℝ → ℝ) (k : ℝ) :=
  let w := gauss s k
  w * (1 + log (W s/(4*B^2*(π^4/15))) + log s - log m) +
    w * log (k/s) - w*k + w*(k/s)^2 + w*logPlanck k + w*log (G k)

private lemma tangent {s B m k : ℝ} {D G : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 < B) (hm : 0 < m) (hk : 0 < k) (hg : 0 < G k)
    (hcap : G k/(4*B^2*k^2) ≤ D k) :
    m*L s B m G k ≤ W s*(D k*weight k) := by
  let c := W s/(4*B^2*(π^4/15))
  let x := c*f₀ k*G k/gauss s k
  have hw := W_pos hs
  have hc : 0 < c := by unfold c; positivity
  have hf := f₀_pos hk
  have hw' : 0 < gauss s k := exp_pos _
  have hx : 0 < x := by unfold x; positivity
  have he : log x =
      log c + (log k - k + logPlanck k) + log (G k) - (-(k/s)^2) := by
    unfold x
    rw [log_div (by positivity) hw'.ne', log_mul (by positivity) hg.ne',
        log_mul hc.ne' hf.ne', log_f₀ hk, gauss, log_exp]
  have hL : L s B m G k = gauss s k * (1 + log x - log m) := by
    rw [he]
    unfold L c
    rw [log_div hk.ne' hs.ne']
    ring
  rw [hL, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (log_tangent hx hm) hw'.le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (cap_weight hk hB hcap) hw.le)
  unfold x c
  rw [mul_div_cancel₀ _ hw'.ne']
  ring

private lemma integrated_lower {s B m : ℝ} {G : ℝ → ℝ} (hs : 0 < s)
    (hi : IntegrableOn (fun k => gauss s k * log (G k)) (Ioi 0)) :
    IntegrableOn (L s B m G) (Ioi 0) ∧
    W s*(1-log m) + threshold s B - cost s G ≤ ∫ k in Ioi 0, L s B m G k := by
  have h₁ := (gauss_integrable hs).mul_const (1 + log (W s/(4*B^2*(π^4/15))) + log s - log m)
  have h₂ := gauss_log_integrable hs
  have h₃ := gauss_linear_integrable hs
  have h₄ := gauss_square_integrable hs
  have h₅ := logPlanck_gaussian_integrable s
  have hj := ((((h₁.add h₂).sub h₃).add h₄).add h₅)
  refine ⟨hj.add hi, ?_⟩
  unfold cost L threshold
  erw [integral_add hj hi, integral_add (((h₁.add h₂).sub h₃).add h₄) h₅,
       integral_add ((h₁.add h₂).sub h₃) h₄, integral_sub (h₁.add h₂) h₃,
       integral_add h₁ h₂, integral_mul_const, gauss_mass hs,
       gauss_log hs, gauss_linear hs, gauss_square hs]
  linarith only [cubicMoment_le hs]

theorem gaussian_tangent {s B m : ℝ} {D G : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 < B) (hm : 0 < m)
    (hG : ∀ k > 0, 0 < G k) (hcap : ∀ k > 0, G k/(4*B^2*k^2) ≤ D k)
    (hi : IntegrableOn (fun k => gauss s k * log (G k)) (Ioi 0))
    (hD : IntegrableOn (fun k => D k*weight k) (Ioi 0)) :
    m*(W s*(1-log m) + threshold s B - cost s G) ≤ W s * luminosity D := by
  obtain ⟨hj,hl⟩ := integrated_lower (B := B) (m := m) hs hi
  have he := setIntegral_mono_on (hj.const_mul m) (hD.const_mul (W s))
    measurableSet_Ioi (fun k hk => tangent hs hB hm hk (hG k hk) (hcap k hk))
  rw [integral_const_mul, integral_const_mul, ← luminosity_weight] at he
  exact (mul_le_mul_of_nonneg_left hl hm.le).trans he

/-- Jensen's bound with the explicit cubic lower threshold. -/
theorem gaussian_jensen {s B : ℝ} {D G : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 < B)
    (hG : ∀ k > 0, 0 < G k) (hcap : ∀ k > 0, G k/(4*B^2*k^2) ≤ D k)
    (hi : IntegrableOn (fun k => gauss s k * log (G k)) (Ioi 0))
    (hD : IntegrableOn (fun k => D k*weight k) (Ioi 0)) :
    (threshold s B - cost s G) / W s ≤ log (luminosity D) := by
  let X := (threshold s B - cost s G)/W s
  have hw := W_pos hs
  have he := gaussian_tangent hs hB (exp_pos X) hG hcap hi hD
  have hx : W s*(1-log (exp X)) + threshold s B - cost s G = W s := by
    rw [log_exp]
    unfold X
    field_simp
    ring
  rw [hx, mul_comm, mul_le_mul_iff_right₀ hw] at he
  exact (le_log_iff_exp_le ((exp_pos X).trans_le he)).mpr he

/-- This is the continuum criterion used by the warm and cold tests. -/
theorem gaussian_uniform {s B τ : ℝ} {D G : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 < B)
    (hG : ∀ k > 0, 0 < G k) (hcap : ∀ k > 0, G k/(4*B^2*k^2) ≤ D k)
    (hi : IntegrableOn (fun k => gauss s k * log (G k)) (Ioi 0))
    (hD : IntegrableOn (fun k => D k*weight k) (Ioi 0))
    (hgap : W s*τ/8 < threshold s B - cost s G) :
    1+τ/8 < luminosity D := by
  have he := gaussian_tangent hs hB zero_lt_one hG hcap hi hD
  rw [log_one] at he
  apply lt_of_mul_lt_mul_left _ (W_pos hs).le
  linarith only [he, hgap]

end HawkingRadiation.Uniform
