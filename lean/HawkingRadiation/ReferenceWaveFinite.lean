import HawkingRadiation.ReferenceWaveRemainder

/-! # The finite spherical response of matched exteriors

The limit is given by convergent integrals. The main statement
retains the temperature-dependent coefficients, so it only requires
convergence of the exterior and no differentiability in temperature.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {t δ μ : ℕ → ℝ} {D : ℕ → ℝ → ℝ}
  {α m A b k : ℝ} {g : ℝ → ℝ}

theorem finite_limit (h : ∀ n, Profile (e n) (t n) α (δ n) (μ n))
    (hD : ∀ n, PhysicalSpectrum (thermal (e n) (t n)) (t n) (D n))
    (ht : Tendsto t atTop (𝓝 0)) (hm : Tendsto μ atTop (𝓝 m))
    (ha : Tendsto (fun n => (e n).A 1) atTop (𝓝 A))
    (hb : Tendsto (fun n => shift (e n) (t n) (δ n)) atTop (𝓝 b))
    (hs : Tendsto (fun n => start (δ n)/t n) atTop (𝓝 (1/A)))
    (hg : ∀ r, 2 ≤ r → Tendsto (fun n => (e n).g r) atTop (𝓝 (g r)))
    (hl : Tendsto (fun n => lead (e n).g 12) atTop (𝓝 (lead g 12))) :
    FinitePower (response m A b g) ∧
    Tendsto (fun n => (luminosity (D n) - 1 - Spectrum.powerSlope (μ n) ((e n).A 1)*(e n).τ -
        Finite.kappa (μ n) ((e n).A 1) (shift (e n) (t n) (δ n)) 0*
          (e n).τ^2*log (1/t n))/t n^2)
      atTop (𝓝 (luminosity (response m A b g))) ∧
    ∀ k, 0 < k → Tendsto
      (fun n => remainder (D n) (t n) (μ n) ((e n).A 1) (shift (e n) (t n) (δ n)) k)
      atTop (𝓝 (response m A b g k)) := by
  obtain ⟨N,hw,hv⟩ := walls h hD ht hm
  let R (n : ℕ) := remainder (D n) (t n) (μ n) ((e n).A 1) (shift (e n) (t n) (δ n))
  have hf (n : ℕ) : FinitePower (D n) := (hD n).integrable
    (thermal_speed _ (h n).time) (h n).time (thermal_envelope _ (h n).time)
  have he (k : ℝ) (hk : 0 < k) :
      Tendsto (fun n => R n k) atTop (𝓝 (response m A b g k)) := by
    let w (n : ℕ) := Classical.choice (hv n k hk)
    have h₀ : Inner.Track w δ μ α A b g := ⟨h,hk,ht,ha,hb,hs,hg,hl⟩
    have hu := h₀.power_limit (fun n => hw.density_mem n hk) (hw.pointwise hk)
      (pointwise h ht ha h₀.lapse_pos hw hk w)
    apply ((Outer.wall_limit hw ht hk).add hu).congr'
    filter_upwards with n
    unfold R remainder linearTerm logTerm Inner.drift
    ring
  have hc : ∀ᶠ n in atTop, ∀ k, 0 < k → |R n k| ≤ control α k := by
    filter_upwards [ht.eventually_lt_const (h 0).positive,
      hw.radius.eventually_lt_const zero_lt_one] with n hn hu k hk
    exact point_control (h n) hk hn.le hu.le (Classical.choice (hv n k hk))
      (Classical.choice (hw.solutions n k hk))
  let F (n : ℕ) (k : ℝ) := R n k*weight k
  have hi (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) :=
    (normalized (h n) (hf n)).1.aestronglyMeasurable
  have hd : ∀ᵐ k ∂volume.restrict (Ioi 0),
      Tendsto (fun n => F n k) atTop (𝓝 (response m A b g k*weight k)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun k hk => (he k hk).mul_const _
  have hx : ∀ᶠ n in atTop, ∀ k, 0 < k → ‖F n k‖ ≤ control α k*weight k := by
    filter_upwards [hc] with n hn k hk
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk)]
    exact mul_le_mul_of_nonneg_right (hn _ hk) (weight_pos hk).le
  refine ⟨Integrable.mono' (tame_control α).integrable
    (aestronglyMeasurable_of_tendsto_ae atTop hi hd) ?_,?_,he⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,hd] with k hk hu
    exact le_of_tendsto hu.norm (hx.mono fun _ hn => hn k hk)
  rw [luminosity_integral]
  have hh := tendsto_integral_filter_of_dominated_convergence _
    (.of_forall hi) (hx.mono fun _ hn =>
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hk => hn _ hk)
        (tame_control α).integrable hd
  apply hh.congr'
  filter_upwards with n
  exact (luminosity_integral _).symm.trans (normalized (h n) (hf n)).2

end HawkingRadiation.ReferenceWave
