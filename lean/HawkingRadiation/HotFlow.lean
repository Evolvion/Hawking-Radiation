import HawkingRadiation.HotPoisson
import HawkingRadiation.HotAnalytic

/-! From finite radial propagators to the hot bound. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology ComplexConjugate

/-- Finite constant leads, with one optical speed on the segment across
frequencies, bounded density, and the geometric mass envelope. -/
structure FiniteLead (t : ℝ) where
  B : ℝ
  X : ℝ
  left : t ≤ B
  g : ℝ → ℝ
  speed : ∀ R ∈ Ioo B X, g R ∈ Ioc 0 (1-t/R)
  wave : ∀ k : ℂ, LeadFlow B X k
  optical : ∀ k, (wave k).v = fun R => 1/g R
  finite : ∃ V : ℝ, 0 ≤ V ∧ ∀ R ∈ Ioo B X, 1/g R ≤ V

namespace FiniteLead
variable {t : ℝ} (p : FiniteLead t)

def A (k : ℂ) := (p.wave k).a p.X

def transmission (k : ℝ) := 1/‖p.A k‖^2

theorem reflection {k : ℂ} (hk : 0 ≤ k.im) : p.A (-conj k) = conj (p.A k) :=
  (p.wave k).reflection hk (p.wave _) (by rw [p.optical, p.optical])

theorem entire : Differentiable ℂ p.A := by
  obtain ⟨V,hV,hv⟩ := p.finite
  exact terminal_differentiable p.wave hV
    (fun x hx => ⟨one_div_nonneg.mpr (p.speed x hx).1.le, hv x hx⟩) p.optical

theorem bounded : BoundedAmplitude p.A where
  analytic k _ := p.entire.analyticAt k
  lower k hk := (p.wave k).lower hk _ (right_mem_Icc.mpr (p.wave k).order)
  upper := ⟨p.X/p.B, fun k hk => (p.wave k).upper hk _ (right_mem_Icc.mpr (p.wave k).order)⟩
  even k := by
    have he := p.reflection (k := (k:ℂ)) (by simp)
    rw [Complex.conj_ofReal] at he
    rw [Complex.ofReal_neg,he,Complex.norm_conj]

lemma range (k : ℝ) : p.transmission k ∈ Ioc 0 1 := by
  have hp := p.bounded.lower k (by simp)
  have hq : 1 ≤ ‖p.A k‖^2 := by nlinarith
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hq),
    (div_le_one (zero_lt_one.trans_le hq)).mpr hq⟩

private def imaginary (σ : ℝ) : ImaginaryLead t σ :=
  let q := p.wave (Complex.I*σ)
  { B := p.B, X := p.X, g := p.g, left := p.left, order := q.order, speed := p.speed
    a := fun R => (q.a R).re
    b := fun R => (q.b R).re
    ca := Complex.continuous_re.comp_continuousOn q.ca
    cb := Complex.continuous_re.comp_continuousOn q.cb
    a₀ := by rw [q.a₀,Complex.one_re]
    b₀ := by rw [q.b₀,Complex.zero_re]
    da := by
      intro R hr
      have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt R (q.da R hr)
      refine hd.congr_deriv ?_
      exact Complex.div_ofReal_re _ _
    db := by
      intro R hr
      have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt R (q.db R hr)
      refine hd.congr_deriv ?_
      change (q.a R / R + 2*Complex.I*(Complex.I*σ)*q.v R*q.b R).re = _
      have hv : q.v = fun R => 1/p.g R := p.optical _
      rw [hv,Complex.add_re,Complex.div_ofReal_re]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring }

def poissonLead {σ : ℝ} (hs : 0 < σ) : PoissonLead t σ p.transmission where
  toImaginaryLead := p.imaginary σ
  range_G k _ := p.range k
  integrable := (p.bounded.poisson hs (G := p.transmission) (fun _ _ => rfl)).1
  poisson := by
    have he := p.reflection (k := Complex.I*σ) (by simpa using hs.le)
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg] at he
    have hn : ‖p.A (Complex.I*σ)‖ = |(p.A (Complex.I*σ)).re| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.conj_eq_iff_re.mp he.symm]
    rw [(p.bounded.poisson hs (G := p.transmission) (fun _ _ => rfl)).2, hn, log_abs]
    rfl

theorem measurable : Measurable p.transmission := by
  have hc : Continuous p.A := p.entire.continuous
  unfold transmission
  fun_prop

theorem integral_lower_bound {τ y : ℝ} (q : FiniteLead (τ/(4*π))) (ht : 0 < τ)
    (hy : 5 ≤ y) :
    Real.exp (-y)*(y*(y^2/2 + 1.63 - π^2/τ) + y + 1) ≤
      ∫ k in Ioi 0, f₀ k*q.transmission k := by
  obtain ⟨hi,hb⟩ := log_budget ht (G := fun _ => q.transmission) (Γ := q.transmission)
    (fun n => q.poissonLead (by positivity)) (fun _ _ => tendsto_const_nhds)
    (fun k _ => (q.range k).1)
  exact integral_lower q.measurable (fun k _ => q.range k) hi hb hy

end FiniteLead

/-- Dominated convergence against the scalar Planck weight removes the
leads without measurability or positivity hypotheses on the limiting
transmission. The same strict endpoint margin holds at the limit. -/
theorem hot_of_leads {τ : ℝ} (ht : τ ∈ Icc 0.65 1)
    (p : ℕ → FiniteLead (τ/(4*π))) {Γ : ℝ → ℝ}
    (hlim : ∀ k > 0, Tendsto (fun n => (p n).transmission k) atTop (𝓝 (Γ k))) :
    1.1275 < luminosity (scalar τ Γ) ∧ 1+τ/8 < luminosity (scalar τ Γ) := by
  have ht' : 0 < τ := (by norm_num : (0:ℝ) < 0.65).trans_le ht.1
  obtain ⟨y,hy,hb⟩ := hotBound_uniform ht
  have he : Tendsto (fun n => ∫ k in Ioi 0, f₀ k*(p n).transmission k)
      atTop (𝓝 (∫ k in Ioi 0, f₀ k*Γ k)) := by
    refine tendsto_integral_of_dominated_convergence f₀ (fun n =>
      (integrable_transmission (p n).measurable (fun k _ => (p n).range k)).1)
      integrable_f₀ ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hh := (p n).range k
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (f₀_pos hk) hh.1)]
      exact mul_le_of_le_one_right (f₀_pos hk).le hh.2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact (hlim k hk).const_mul _
  have hu : 1.1275 < luminosity (scalar τ Γ) := by
    rw [luminosity_scalar ht']
    have hv := ge_of_tendsto he (.of_forall fun n => (p n).integral_lower_bound ht' hy)
    refine hb.trans_le (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ 60/(π^2*τ^2))))
    unfold hotBound
    ring
  exact ⟨hu, by linarith [ht.2]⟩

end HawkingRadiation.Uniform
