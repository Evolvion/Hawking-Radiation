import HawkingRadiation.WarmPrimitive
import HawkingRadiation.GaussianLimit

/-! # Improved logarithmic sum rule for the physical transmission -/
noncomputable section
namespace HawkingRadiation.Uniform
open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {e : Exterior} {t : ℝ} {a b : ℕ → ℝ}

/-- Exhaust the physical problem along any prescribed free endpoints. -/
theorem exterior_segments (e : Exterior) (ha : ∀ n, horizonScale e < a n)
    (hab : ∀ n, a n ≤ b n) (ha' : Tendsto a atTop (𝓝 (horizonScale e)))
    (hb : Tendsto b atTop atTop) :
    ∃ p : ∀ n, Segment (a n) (b n),
    (∀ n, (p n).v = fun r => 1/thermal e (horizonScale e) r) ∧
    ∀ k > 0, Tendsto (fun n => probability (p n).A k)
      atTop (𝓝 (unscale (horizonScale e) (exteriorSpectrum e) k)) := by
  let t := horizonScale e
  have ht := horizonScale_pos e
  let v (r : ℝ) := 1/thermal e t r
  have hg := thermal_speed e ht
  have hc (n : ℕ) : ContinuousOn v (Icc (a n) (b n)) := fun r hr =>
    (continuousAt_const.div (hg.diff ((ha n).trans_le hr.1)).continuousAt
      (hg.pos ((ha n).trans_le hr.1)).ne').continuousWithinAt
  have hv (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (a n) (b n)) : 0 ≤ v r :=
    one_div_nonneg.mpr (hg.pos ((ha n).trans hr.1)).le
  choose wave hw using fun n => finite_wave (hg.radius_pos (ha n)) (hab n) v (hc n) (hv n)
  have hf (n : ℕ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ r ∈ Ioo (a n) (b n), v r ≤ V := by
    obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc n)
    refine ⟨V,(norm_nonneg _).trans (hV _ (left_mem_Icc.mpr (hab n))),?_⟩
    intro r hr
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hV r (Ioo_subset_Icc_self hr))
  refine ⟨fun n => ⟨v,wave n,hw n,hf n⟩,fun _ => rfl,?_⟩
  intro k hk
  obtain ⟨P,Q,ho,hi,R,hR,he⟩ := exteriorSpectrum_physical e k hk
  rw [unscale,he,Solution.D,mul_div_cancel₀ _ (by positivity)]
  exact transmission_limit ho hi hg ht hk hR ha ha' hb (fun n => wave n k) (fun n => hw n k)

private lemma poisson_upper {σ : ℝ} (p : FiniteLead (horizonScale e))
    (hg : p.g = thermal e (horizonScale e)) (hs : 0 < σ) :
    (∫ k in Ioi 0, ‖poissonLoss σ p.transmission k‖) ≤ π^2*(2+e.τ)/(3*e.τ) := by
  let h := p.poissonLead hs
  have he : (∫ k in Ioi 0, ‖poissonLoss σ p.transmission k‖) =
      ∫ k in Ioi 0, poissonLoss σ p.transmission k := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k hk
    have hh := p.range k
    exact Real.norm_of_nonneg (mul_nonneg (by positivity)
      (neg_nonneg.mpr (log_nonpos hh.1.le hh.2)))
  rw [he,h.poisson,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h.warm_bound (horizonScale_pos e) hs e hg)
    pi_pos.le).trans_eq ?_
  have := e.temperature.1
  unfold horizonScale
  field_simp
  ring

/-- This estimate uses the nonnegative primitive of the speed instead of
the pointwise mass envelope. -/
theorem warm_log_budget (e : Exterior) :
    (∫ k in Ioi 0, -log (unscale (horizonScale e) (exteriorSpectrum e) k)) ≤
      π^2*(2+e.τ)/(3*e.τ) := by
  let t := horizonScale e
  let a (n : ℕ) := t+1/(n+1:ℝ)
  let b (n : ℕ) := t+(n+1:ℝ)
  have ha (n : ℕ) : t < a n := lt_add_of_pos_right _ (by positivity)
  have hab (n : ℕ) : a n ≤ b n := by
    refine add_le_add_right ((div_le_one (by positivity : 0 < (n+1:ℝ))).mpr ?_ |>.trans ?_) t
    · simp
    · simp
  have ha' : Tendsto a atTop (𝓝 t) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨q,hq,hl⟩ := exterior_segments e ha hab ha' hb
  have ht := horizonScale_pos e
  let p (n : ℕ) : FiniteLead t :=
    { B := a n, X := b n, g := thermal e t, left := (ha n).le
      speed := fun r hr => ⟨(thermal_speed e ht).pos ((ha n).trans hr.1),
        thermal_envelope e ht r ((ha n).trans hr.1)⟩
      wave := (q n).wave, optical := fun k => ((q n).optical k).trans (hq n)
      finite := by have hh := (q n).finite; rw [hq n] at hh; exact hh }
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) := poissonLoss (n+1) (p n).transmission
  let f (k : ℝ) := -log (unscale t (exteriorSpectrum e) k)
  have hi (n : ℕ) : Integrable (F n) μ := ((p n).poissonLead (by positivity)).integrable
  have hlim : ∀ᵐ k ∂μ, Tendsto (fun n => F n k) atTop (𝓝 (f k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact tendsto_poisson (G := fun n => (p n).transmission) (hl k hk)
      ((exteriorSpectrum_physical e).transmission_bounds ht k hk).1
  have hfat : liminf (fun n => ∫⁻ k, ‖F n k‖ₑ ∂μ) atTop ≤
      ENNReal.ofReal (π^2*(2+e.τ)/(3*e.τ)) := by
    apply liminf_le_of_frequently_le'
    refine .of_forall fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    exact ENNReal.ofReal_le_ofReal (poisson_upper (p n) rfl (by positivity))
  have hnorm := (lintegral_enorm_le_liminf_of_tendsto hlim
    (fun n => (hi n).1.aemeasurable.enorm)).trans hfat
  have hf := (exterior_log_budget e).1
  refine (integral_mono hf hf.norm (fun k => le_abs_self _)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hf.1]
  have := e.temperature.1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hnorm

end HawkingRadiation.Uniform
