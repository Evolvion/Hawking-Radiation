import HawkingRadiation.HotEstimate

/-! A direct finite-lead estimate on the positive imaginary axis. Completing
a square in the amplitude energy avoids any pointwise high-frequency
asymptotics for the Riccati variable. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

/-- At imaginary frequency `i σ` the finite-lead system has real coefficients.
The only geometric upper bound used here is the mass envelope. -/
structure ImaginaryLead (t σ : ℝ) where
  B : ℝ
  X : ℝ
  left : t ≤ B
  order : B ≤ X
  g : ℝ → ℝ
  speed : ∀ R ∈ Ioo B X, g R ∈ Ioc 0 (1-t/R)
  a : ℝ → ℝ
  b : ℝ → ℝ
  ca : ContinuousOn a (Icc B X)
  cb : ContinuousOn b (Icc B X)
  a₀ : a B = 1
  b₀ : b B = 0
  da : ∀ R ∈ Ioo B X, HasDerivAt a (b R/R) R
  db : ∀ R ∈ Ioo B X, HasDerivAt b (a R/R-2*σ*b R/g R) R

private def phase (t σ R : ℝ) := (1-t/R)^2/(2*t*σ)

private lemma phase_deriv {t σ R : ℝ} (ht : 0 < t) (hs : 0 < σ) (hR : 0 < R) :
    HasDerivAt (phase t σ) ((1-t/R)/(σ*R^2)) R := by
  have hd := (hasDerivAt_const R t).fun_div (hasDerivAt_id' R) hR.ne'
  refine ((((hd.const_sub 1).fun_pow 2).div_const (2*t*σ))).congr_deriv ?_
  norm_num
  field_simp

private lemma energy_ineq {t σ R g : ℝ} (hs : 0 < σ) (hR : 0 < R)
    (hg : g ∈ Ioc 0 (1-t/R)) (a b : ℝ) :
    2*a*(b/R) + 2*b*(a/R-2*σ*b/g) ≤ (a^2+b^2)*((1-t/R)/(σ*R^2)) := by
  have hg' : 0 < g := hg.1
  calc
    _ ≤ (a^2+b^2)*(g/(σ*R^2)) := by
      apply le_of_sub_nonneg
      rw [show (a^2+b^2)*(g/(σ*R^2)) - (2*a*(b/R) + 2*b*(a/R-2*σ*b/g)) =
        ((g*a-2*σ*R*b)^2+(g*b)^2)/(g*σ*R^2) by field_simp; ring]
      positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg.2 (by positivity))
      (by positivity)

/-- The finite-lead bound is uniform in the truncation and the imaginary frequency. -/
theorem ImaginaryLead.bound {t σ : ℝ} (h : ImaginaryLead t σ) (ht : 0 < t) (hs : 0 < σ) :
    σ * log (h.a h.X) ≤ 1/(4*t) := by
  let E (R : ℝ) := (h.a R^2+h.b R^2)*exp (-phase t σ R)
  have hpos (R : ℝ) (hr : R ∈ Icc h.B h.X) : 0 < R := ht.trans_le (h.left.trans hr.1)
  have hphase : ContinuousOn (phase t σ) (Icc h.B h.X) :=
    ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun R hr => (hpos R hr).ne'))).pow 2).div_const _
  have hcont : ContinuousOn E (Icc h.B h.X) :=
    ((h.ca.pow 2).add (h.cb.pow 2)).mul (continuous_exp.comp_continuousOn hphase.neg)
  have hderiv (R : ℝ) (hr : R ∈ Ioo h.B h.X) :
      HasDerivAt E (((2*h.a R*(h.b R/R) + 2*h.b R*(h.a R/R-2*σ*h.b R/h.g R)) -
        (h.a R^2+h.b R^2)*((1-t/R)/(σ*R^2)))*exp (-phase t σ R)) R := by
    have he := ((h.da R hr).fun_pow 2).add ((h.db R hr).fun_pow 2)
    have hc := (phase_deriv ht hs (hpos R (Ioo_subset_Icc_self hr))).neg.exp
    refine (he.mul hc).congr_deriv ?_
    norm_num
    ring
  have hanti : AntitoneOn E (Icc h.B h.X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont
    · rw [interior_Icc]
      exact fun R hr => (hderiv R hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro R hr
      rw [(hderiv R hr).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (energy_ineq hs (hpos R (Ioo_subset_Icc_self hr)) (h.speed R hr) _ _)) (exp_pos _).le
  have hx := hanti (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order
  unfold E at hx
  rw [h.a₀, h.b₀, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, one_mul] at hx
  have hp : 0 ≤ phase t σ h.B := by unfold phase; positivity
  have he := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at he
  have hR := hpos h.X (right_mem_Icc.mpr h.order)
  have hphase' : phase t σ h.X ≤ 1/(2*t*σ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hb := (div_le_one hR).mpr (h.left.trans h.order)
    nlinarith [div_pos ht hR]
  by_cases hn : h.a h.X = 0
  · rw [hn, log_zero, mul_zero]; positivity
  have hl := (log_le_iff_le_exp (sq_pos_of_ne_zero hn)).mpr
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (he.trans (exp_le_exp.mpr hphase')))
  rw [log_pow] at hl
  norm_num at hl
  field_simp at hl ⊢
  linarith

/-- The nonnegative Poisson integrand, without its 1/π prefactor. -/
def poissonLoss (σ : ℝ) (G : ℝ → ℝ) (k : ℝ) := σ^2/(σ^2+k^2)*(-log (G k))

/-- The Poisson formula for a finite-lead transmission evaluated at one
imaginary frequency. Integrability is explicit, since a divergent Bochner
integral would default to zero in Lean. -/
structure PoissonLead (t σ : ℝ) (G : ℝ → ℝ) extends ImaginaryLead t σ where
  range_G : ∀ k > 0, G k ∈ Ioc 0 1
  integrable : IntegrableOn (poissonLoss σ G) (Ioi 0)
  poisson : (∫ k in Ioi 0, poissonLoss σ G k) = π*σ*log (a X)

lemma PoissonLead.integral_le {τ σ : ℝ} {G : ℝ → ℝ} (h : PoissonLead (τ/(4*π)) σ G)
    (ht : 0 < τ) (hs : 0 < σ) :
    (∫ k in Ioi 0, ‖poissonLoss σ G k‖) ≤ π^2/τ := by
  have he : (∫ k in Ioi 0, ‖poissonLoss σ G k‖) = ∫ k in Ioi 0, poissonLoss σ G k := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k hk
    have hg := h.range_G k hk
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold poissonLoss
    exact mul_nonneg (by positivity) (neg_nonneg.mpr (log_nonpos hg.1.le hg.2))
  rw [he, h.poisson, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.bound (by positivity) hs) pi_pos.le).trans_eq ?_
  field_simp

lemma tendsto_poisson {G : ℕ → ℝ → ℝ} {Γ : ℝ → ℝ} {k : ℝ}
    (h : Tendsto (fun n => G n k) atTop (𝓝 (Γ k))) (hk : 0 < Γ k) :
    Tendsto (fun n : ℕ => poissonLoss (n+1 : ℝ) (G n) k) atTop (𝓝 (-log (Γ k))) := by
  have hz : Tendsto (fun n : ℕ => k * (1 / (n+1 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul k
  have he : Tendsto (fun n : ℕ => 1/(1+(k*(1/(n+1:ℝ)))^2)) atTop (𝓝 (1:ℝ)) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div
      ((hz.pow 2).const_add 1) (by norm_num)
  have heq (n : ℕ) : 1/(1+(k*(1/(n+1:ℝ)))^2) = (n+1:ℝ)^2/((n+1:ℝ)^2+k^2) := by
    field_simp
  simpa only [one_mul, heq, poissonLoss] using he.mul (h.log hk.ne').neg

/-- A single diagonal limit handles both the removal of the leads and the
imaginary frequency tending to infinity. -/
theorem log_budget {τ : ℝ} (ht : 0 < τ) {G : ℕ → ℝ → ℝ} {Γ : ℝ → ℝ}
    (h : ∀ n : ℕ, PoissonLead (τ/(4*π)) (n+1) (G n))
    (hlim : ∀ k > 0, Tendsto (fun n => G n k) atTop (𝓝 (Γ k)))
    (hΓ : ∀ k > 0, 0 < Γ k) :
    IntegrableOn (fun k => -log (Γ k)) (Ioi 0) ∧ (∫ k in Ioi 0, -log (Γ k)) ≤ π^2/τ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) := poissonLoss (n+1) (G n)
  let f (k : ℝ) := -log (Γ k)
  have hi (n : ℕ) : Integrable (F n) μ := (h n).integrable
  have htend : ∀ᵐ k ∂μ, Tendsto (fun n => F n k) atTop (𝓝 (f k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact tendsto_poisson (hlim k hk) (hΓ k hk)
  have hfat : liminf (fun n => ∫⁻ k, ‖F n k‖ₑ ∂μ) atTop ≤ ENNReal.ofReal (π^2/τ) := by
    apply liminf_le_of_frequently_le'
    refine .of_forall fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    exact ENNReal.ofReal_le_ofReal ((h n).integral_le ht (by positivity))
  have hf : Integrable f μ := integrable_of_tendsto htend (fun n => (hi n).1)
    ((lt_of_le_of_lt hfat ENNReal.ofReal_lt_top).ne)
  refine ⟨hf, ?_⟩
  have hnorm := (lintegral_enorm_le_liminf_of_tendsto htend
    (fun n => (hi n).1.aemeasurable.enorm)).trans hfat
  change (∫ k, f k ∂μ) ≤ π^2/τ
  refine (integral_mono hf hf.norm (fun k => le_abs_self _)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hf.1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hnorm

/-- The high-temperature luminosity from finite-lead data and the Poisson formula. -/
theorem hot_of_poisson {τ : ℝ} (ht : τ ∈ Icc 0.65 1)
    {G : ℕ → ℝ → ℝ} {Γ : ℝ → ℝ} (hm : Measurable Γ)
    (h : ∀ n : ℕ, PoissonLead (τ/(4*π)) (n+1) (G n))
    (hlim : ∀ k > 0, Tendsto (fun n => G n k) atTop (𝓝 (Γ k)))
    (hΓ : ∀ k > 0, 0 < Γ k) :
    1.1275 < luminosity (scalar τ Γ) := by
  have hp (k : ℝ) (hk : 0 < k) : Γ k ∈ Ioc 0 1 :=
    ⟨hΓ k hk, le_of_tendsto (hlim k hk) (.of_forall fun n => ((h n).range_G k hk).2)⟩
  obtain ⟨hi,hb⟩ := log_budget ((by norm_num : (0:ℝ) < 0.65).trans_le ht.1) h hlim hΓ
  exact hot_luminosity ht hm hp hi hb

end HawkingRadiation.Uniform
