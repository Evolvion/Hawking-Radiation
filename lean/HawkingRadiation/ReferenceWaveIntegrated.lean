import HawkingRadiation.ReferenceWaveDenominator

/-! # Physical cold expansion through first order

For any matched family with a uniform lower lapse and convergent mass
and lapse, the two corrections add. The conclusion uses the physical
scattering data and is both pointwise and integrated. No bound on a
frequency derivative or prior convergence of the power is needed.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open Transfer Throat HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {t δ μ : ℕ → ℝ} {D N : ℕ → ℝ → ℝ}
  {α m A k : ℝ} (h : ∀ n, Profile (e n) (t n) α (δ n) (μ n))
  (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto (fun n => (e n).A 1) atTop (𝓝 A))
  (hA : 0 < A)

include h ht ha hA

theorem pointwise (hw : Wall t (fun n => t n*12) μ N m)
    (hk : 0 < k) (w : ∀ n, AtCut (e n) (t n) k (D n k) (N n k)) :
    Tendsto (fun n => (D n k - N n k)/t n) atTop (𝓝 (loss k/A)) := by
  have hi : Tendsto (fun n => (1-(w n).L)/t n) atTop (𝓝 (loss k/A)) :=
    incoming_limit h (fun n => (w n).incoming) hk ht ha hA
  have hu : Tendsto (fun n => 1-(w n).L) atTop (𝓝 0) := by
    have hh := hi.mul ht
    rw [mul_zero] at hh
    exact hh.congr' (.of_forall fun n => div_mul_cancel₀ _ (h n).time.ne')
  have he : Tendsto (fun n => ((w n).d-(w n).L)/t n) atTop (𝓝 0) := by
    have hv := (hu.sqrt.const_mul (2*C*k)).add (ht.const_mul (C*k^2))
    rw [sqrt_zero,mul_zero,mul_zero,add_zero] at hv
    have hz := ht.const_mul k
    rw [mul_zero] at hz
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hv (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/24)] with n hn
    exact (w n).error (h n) hk (hw.density_mem n hk) hn.le
  have hd : Tendsto (fun n => (1-(w n).d)/t n) atTop (𝓝 (loss k/A)) := by
    have hh := hi.sub he
    rw [sub_zero] at hh
    exact hh.congr' (.of_forall fun n => by ring)
  have hd' : Tendsto (fun n => (w n).d) atTop (𝓝 1) := by
    have hh := (hd.mul ht).const_sub 1
    rw [mul_zero,sub_zero] at hh
    apply hh.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h n).time.ne',sub_sub_cancel]
  have hn : Tendsto (fun n => N n k) atTop (𝓝 1) := by
    have hh := ((hw.pointwise hk).mul ht).add_const 1
    rw [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h n).time.ne',sub_add_cancel]
  have hD : Tendsto (fun n => D n k) atTop (𝓝 1) := by
    have hh := hn.div hd' one_ne_zero
    rw [div_one] at hh
    exact hh.congr' (.of_forall fun n => ((w n).formula (h n) hk).symm)
  have hh := hD.mul hd
  rw [one_mul] at hh
  exact hh.congr' (.of_forall fun n =>
    ((w n).difference (h n) hk (hw.density_mem n hk)).symm)

theorem integrated (hw : Wall t (fun n => t n*12) μ N m)
    (w : ∀ n k, 0 < k → Nonempty (AtCut (e n) (t n) k (D n k) (N n k)))
    (hf : ∀ n, FinitePower (D n)) :
    Tendsto (fun n => (luminosity (D n)-luminosity (N n))/t n)
      atTop (𝓝 ((12*π - 2*Support.seriesMoment) / A)) := by
  have hh : Tendsto (fun n => ∫ k in Ioi 0, increment (t n) (D n) (N n) k) atTop
      (𝓝 (∫ k in Ioi 0, (loss k / A) * weight k)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k => frequencyBound α k * weight k)
      (.of_forall fun n => (increment_integrable (hf n) (hw.integrable n) _).aestronglyMeasurable)
      ?_ (frequency_integrable α) ?_
    · filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      obtain ⟨u⟩ := w n k hk
      rw [increment,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk)]
      exact mul_le_mul_of_nonneg_right (cost_bound u (h n) hk (hw.density_mem n hk) hn.le)
        (weight_pos hk).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact (pointwise h ht ha hA hw hk (fun n => Classical.choice (w n k hk))).mul_const _
  rw [weighted_loss] at hh
  exact hh.congr' (.of_forall fun n => increment_integral (hf n) (hw.integrable n) (t n))

theorem matched (hm : Tendsto μ atTop (𝓝 m))
    (hD : ∀ n, PhysicalSpectrum (thermal (e n) (t n)) (t n) (D n)) :
    Tendsto (fun n => (luminosity (D n)-1)/(e n).τ) atTop
      (𝓝 (cost Support.seriesMoment m A / (4*π))) ∧
    ∀ k, 0 < k → Tendsto (fun n => (D n k-1)/(e n).τ) atTop
      (𝓝 (Spectrum.correction m A k)) := by
  obtain ⟨N,hw,w⟩ := walls h hD ht hm
  have hf (n : ℕ) : FinitePower (D n) := (hD n).integrable
    (thermal_speed _ (h n).time) (h n).time (thermal_envelope _ (h n).time)
  constructor
  · have hh := (hw.cost.add (integrated h ht ha hA hw w hf)).div_const (4*π)
    apply hh.congr'
    filter_upwards with n
    rw [(h n).scale,luminosity_integral (N n)]
    ring
  · intro k hk
    have hh := ((hw.pointwise hk).add (pointwise h ht ha hA hw hk
      (fun n => Classical.choice (w n k hk)))).div_const (4*π)
    rw [loss_eq hk,show (m*(π*k) + 4*π*Spectrum.b k / A)/(4*π) = Spectrum.correction m A k
      by unfold Spectrum.correction; field_simp] at hh
    apply hh.congr'
    filter_upwards with n
    rw [(h n).scale]
    ring

end HawkingRadiation.ReferenceWave
