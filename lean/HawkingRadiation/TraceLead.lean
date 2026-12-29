import HawkingRadiation.TraceLeadCorrection

/-! # Exact logarithmic transmission trace on a finite lead

The Poisson kernels tend to one. On the imaginary axis the correction
in the real Riccati equation tends to zero, including its endpoint term.
The two limits identify the full logarithmic integral.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.FiniteLead

variable {t : ℝ} (p : FiniteLead t)

theorem loss_integrable (ht : 0 < t) :
    IntegrableOn (fun k => -log (p.transmission k)) (Ioi 0) := by
  have he : 4*π*t/(4*π) = t := by field_simp
  have hh (n : ℕ) : PoissonLead (4*π*t/(4*π)) (n+1) p.transmission := by
    rw [he]
    exact p.poissonLead (by positivity)
  exact (log_budget (τ := 4*π*t) (by positivity) (G := fun _ => p.transmission)
    (Γ := p.transmission) hh (fun _ _ => tendsto_const_nhds) (fun k _ => (p.range k).1)).1

theorem poisson_limit (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∫ k in Ioi 0, poissonLoss (n+1) p.transmission k) atTop
      (𝓝 (∫ k in Ioi 0, -log (p.transmission k))) := by
  refine tendsto_integral_of_dominated_convergence (fun k => -log (p.transmission k))
    (fun n => (p.poissonLead (σ := n+1) (by positivity)).integrable.1)
    (p.loss_integrable ht) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hl := neg_nonneg.mpr (log_nonpos (p.range k).1.le (p.range k).2)
    have hw : (n+1:ℝ)^2/((n+1:ℝ)^2+k^2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
    rw [poissonLoss,Real.norm_of_nonneg (mul_nonneg (by positivity) hl)]
    exact mul_le_of_le_one_left hl hw
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact tendsto_poisson (G := fun _ => p.transmission) (Γ := p.transmission)
    tendsto_const_nhds (p.range k).1

private def probe (n : ℕ) := (p.poissonLead (σ := n+1) (by positivity)).toImaginaryLead

private theorem probe_ratio (ht : 0 < t) {r : ℝ} (hr : r ∈ Icc p.B p.X) :
    Tendsto (fun n : ℕ => (p.probe n).ratio r) atTop (𝓝 0) := by
  have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2*p.B)
  rw [zero_div] at hh
  refine squeeze_zero (fun n => (p.probe n).ratio_nonneg ht (by positivity) hr) ?_ hh
  intro n
  exact ((p.probe n).ratio_small ht (by positivity) hr).trans_eq (by
    change 1/(2*p.B*(n+1:ℝ)) = 1/(n+1:ℝ)/(2*p.B)
    rw [div_div,mul_comm (2*p.B)])

private theorem probe_integral (ht : 0 < t) (hc : ContinuousOn p.g (Icc p.B p.X))
    {dg : ℝ → ℝ} (hd : ContinuousOn dg (Icc p.B p.X)) :
    Tendsto (fun n : ℕ => ∫ r in Ioc p.B p.X, (p.probe n).traceDensity dg r)
      atTop (𝓝 (∫ r in Ioc p.B p.X, p.g r/r^2)) := by
  have hn (r : ℝ) (hr : r ∈ Icc p.B p.X) : r ≠ 0 := (ht.trans_le (p.left.trans hr.1)).ne'
  have hu := hd.div continuousOn_id hn
  have hv := hc.div (continuousOn_id.pow 2) (fun r hr => pow_ne_zero 2 (hn r hr))
  have hi : ContinuousOn
      (fun r => |p.g r/r^2| + (|dg r/r-p.g r/r^2| + |p.g r/r^2|)) (Icc p.B p.X) :=
    hv.abs.add ((hu.sub hv).abs.add hv.abs)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => ((p.probe n).density_cont ht (by positivity) hc hd).aestronglyMeasurable
      measurableSet_Icc |>.mono_set Ioc_subset_Icc_self)
    (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (p.probe n).density_bound ht (by positivity) (Ioc_subset_Icc_self hr) dg
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hl := p.probe_ratio ht (Ioc_subset_Icc_self hr)
  have he := ((((hl.const_mul (p.g r/r^2)).const_sub (dg r/r-p.g r/r^2)).mul hl).const_add
    (p.g r/r^2))
  rw [mul_zero,add_zero] at he
  exact he

/-- Exact trace formula with the half-line frequency normalization. -/
theorem log_trace (ht : 0 < t) (hc : ContinuousOn p.g (Icc p.B p.X))
    (hg : ∃ dg : ℝ → ℝ, ContinuousOn dg (Icc p.B p.X) ∧
      ∀ x ∈ Ioo p.B p.X, HasDerivAt p.g (dg x) x)
    (hp : ∀ R ∈ Icc p.B p.X, 0 < p.g R) :
    (∫ k in Ioi 0, -log (p.transmission k)) = π/2 * ∫ R in Ioc p.B p.X, p.g R/R^2 := by
  obtain ⟨dg,hd,hg⟩ := hg
  have hr : p.X ∈ Icc p.B p.X := right_mem_Icc.mpr (p.wave 0).order
  have he := ((p.probe_integral ht hc hd).sub
    ((p.probe_ratio ht hr).const_mul (p.g p.X/p.X))).const_mul (π/2)
  rw [mul_zero,sub_zero] at he
  refine tendsto_nhds_unique (p.poisson_limit ht) (he.congr' ?_)
  filter_upwards with n
  have hi := (p.probe n).corrected_integral ht (by positivity) hc hd hg hp
  rw [(p.poissonLead (σ := n+1) (by positivity)).poisson]
  change π/2 * ((∫ r in Ioc (p.probe n).B (p.probe n).X, (p.probe n).traceDensity dg r) -
    ((p.probe n).g (p.probe n).X/(p.probe n).X)*(p.probe n).ratio (p.probe n).X) =
    π*(n+1:ℝ)*log ((p.probe n).a (p.probe n).X)
  rw [← hi]
  ring

end HawkingRadiation.Uniform.FiniteLead
