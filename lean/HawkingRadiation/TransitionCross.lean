import HawkingRadiation.TransitionScale

/-! # Continuity of spherical power and the outer-layer crossing

Uniform endpoint estimates give continuity of the two wave ratios at
each positive frequency. The flux bound gives a local Planck majorant
with no dependence on the asymptotic masses of the family.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {e : ℝ → Exterior} {s : Set ℝ} {a b k : ℝ}

namespace Cross

theorem spectrum_eq (u : Exterior) (hk : 0 < k) :
    exteriorSpectrum u k = transmission k (horizonScale u)
      ((frame u).p k (horizonScale u * 2)) ((frame u).q k (horizonScale u * 2)) := by
  have ht := horizonScale_pos u
  have hr := lt_mul_of_one_lt_right ht (by norm_num : (1:ℝ) < 2)
  have ho := (frame u).out hk
  have hi := (frame u).inc hk
  rw [(exteriorSpectrum_physical u).eq_wave (frame u).speed ht hk ho hi hr,
    ← value_eq ht hk,value_ratio ho hi ht hk hr]
  rfl

theorem planck_bound (u : Exterior) {c : ℝ} (hc : 0 < c) (hu : c ≤ horizonScale u)
    (hk : 0 < k) :
    ‖exteriorSpectrum u k * weight k‖ ≤ f₀ k / (4*c^2*(π^4/15)) := by
  have ht := horizonScale_pos u
  have hD : exteriorSpectrum u k ≤ 1/(4*k^2*c^2) := by
    obtain ⟨P,Q,ho,hi,r,hr,he⟩ := exteriorSpectrum_physical u k hk
    rw [he,← value_eq ht hk]
    exact (value_bounds ho hi ht hk hr).2.trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))
  rw [Real.norm_of_nonneg (mul_nonneg (physical_nonneg _ _ hk) (weight_pos hk).le)]
  refine (mul_le_mul_of_nonneg_right hD (weight_pos hk).le).trans_eq ?_
  unfold weight Spectrum.p f₀
  have := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  field_simp

end Cross

namespace ContinuousFamily

open Cross

theorem spectrum_continuous (he : ContinuousFamily e s) (hk : 0 < k) :
    ContinuousOn (fun u => exteriorSpectrum (e u) k) s := by
  intro τ ht
  have hp := (he.p_cont ht hk (by norm_num : (1:ℝ) < 2)).tendsto
  have hq := (he.q_cont ht hk (by norm_num : (1:ℝ) < 2)).tendsto
  have hc := (he.scale τ ht).tendsto
  have hs := horizonScale_pos (e τ)
  have hr := lt_mul_of_one_lt_right hs (by norm_num : (1:ℝ) < 2)
  have hn := norm_pos_iff.mpr (denom_ne (outer_lt ((frame (e τ)).out hk) hs hr)
    (inner_lt ((frame (e τ)).inc hk) hs hr))
  simp_rw [spectrum_eq _ hk,transmission]
  exact (((hp.norm.pow 2).const_sub 1).mul ((hq.norm.pow 2).const_sub 1)).div
    (((hc.pow 2).const_mul (4*k^2)).mul (((hp.mul hq).const_sub 1).norm.pow 2))
    (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hs)) (sq_pos_of_pos hn)).ne'

/-- The parameter set need not be compact or bounded away from zero.
Near each parameter the positive scale has a common lower bound. -/
theorem power_continuous (he : ContinuousFamily e s) :
    ContinuousOn (fun u => sphericalPower (e u)) s := by
  intro τ ht
  let c := horizonScale (e τ)/2
  have hc : 0 < c := half_pos (horizonScale_pos (e τ))
  simp only [sphericalPower,luminosity_integral]
  refine tendsto_integral_filter_of_dominated_convergence (fun k => f₀ k/(4*c^2*(π^4/15)))
    (.of_forall fun u => (exteriorSpectrum_integrable (e u)).1) ?_
    (integrable_f₀.div_const _) ?_
  · filter_upwards [half_scale he ht] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using planck_bound (e u) hc hu hk
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using
    (he.spectrum_continuous hk τ ht).tendsto.mul_const (weight k)

end ContinuousFamily

theorem charged_power_continuous : ContinuousOn Charged.power (Ioc (0:ℝ) 1) :=
  charged_family.power_continuous

/-- Exact temperature makes continuity of the scale automatic. -/
theorem power_crossing (hab : a < b)
    (ht : ∀ τ ∈ Icc a b, (e τ).τ = τ)
    (hg : ContinuousOn (fun p : ℝ × ℝ => (e p.1).g p.2) (Icc a b ×ˢ Ioi 1))
    (ha : sphericalPower (e a) < Charged.power a)
    (hb : Charged.power b < sphericalPower (e b)) :
    ∃ τ ∈ Ioo a b, (e τ).τ = τ ∧ sphericalPower (e τ) = Charged.power τ := by
  have he : ContinuousFamily e (Icc a b) := by
    refine ⟨(continuousOn_id.div_const (4*π)).congr ?_,hg⟩
    intro τ hτ
    change horizonScale (e τ) = τ/(4*π)
    rw [horizonScale,ht τ hτ]
  have hs : Icc a b ⊆ Ioc (0:ℝ) 1 := by
    intro τ hτ
    rw [← ht τ hτ]
    exact (e τ).temperature
  have hc := he.power_continuous.sub (charged_power_continuous.mono hs)
  obtain ⟨τ,hτ,hh⟩ := intermediate_value_Ioo hab.le hc
    (show (0:ℝ) ∈ Ioo _ _ from ⟨sub_neg.mpr ha,sub_pos.mpr hb⟩)
  exact ⟨τ,hτ,ht τ (Ioo_subset_Icc_self hτ),sub_eq_zero.mp hh⟩

/-- The same finite layer at the two certified temperatures suffices.
The input inequalities concern full powers at the endpoints. -/
theorem outer_layer_crossing
    (ht : ∀ τ ∈ Icc (0.05675:ℝ) 0.05680, (e τ).τ = τ)
    (hg : ContinuousOn (fun p : ℝ × ℝ => (e p.1).g p.2)
      (Icc (0.05675:ℝ) 0.05680 ×ˢ Ioi 1))
    (ha : sphericalPower (e 0.05675) < Charged.power 0.05675)
    (hb : Charged.power 0.05680 < sphericalPower (e 0.05680)) :
    ∃ τ ∈ Ioo (0.05675:ℝ) 0.05680, (e τ).τ = τ ∧
      sphericalPower (e τ) = Charged.power τ :=
  power_crossing (by norm_num) ht hg ha hb

end HawkingRadiation.Response
