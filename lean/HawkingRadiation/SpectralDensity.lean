import HawkingRadiation.SpectralError

/-! # Existence and uniqueness of physical energy quantiles -/

open Filter Set Real MeasureTheory
open scoped Topology Classical
noncomputable section

namespace HawkingRadiation.Spectrum

open HawkingRadiation.Uniform

structure Density (D : ℝ → ℝ) : Prop where
  positive : ∀ k, 0 < k → 0 < D k
  finite : FinitePower D

def normalized (D : ℝ → ℝ) (k : ℝ) := D k/luminosity D

variable {D : ℝ → ℝ} {u x : ℝ}

namespace Density

theorem sphere (e : Exterior) : Density (exteriorSpectrum e) := by
  refine ⟨?_,exteriorSpectrum_integrable e⟩
  intro k hk
  have hh := ((exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk).1
  exact pos_of_mul_pos_right hh (by positivity)

theorem angular (e : Exterior) : Density (Angular.totalSpectrum e) :=
  ⟨fun _ hk => Angular.total_pos e hk,Angular.total_integrable e⟩

variable (h : Density D)
include h

theorem integral_pos {S : Set ℝ} (hs : S ⊆ Ioi 0) (hm : MeasurableSet S)
    (hp : 0 < volume S) : 0 < ∫ k in S, D k*p k := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (h.finite.raw.mono_set hs)).mpr ?_
  · filter_upwards [ae_restrict_mem hm] with k hk
    exact (mul_pos (h.positive k (hs hk)) (p_pos (hs hk))).le
  exact hp.trans_le (measure_mono fun k hk =>
    ⟨(mul_pos (h.positive k (hs hk)) (p_pos (hs hk))).ne',hk⟩)

theorem total_pos : 0 < total D :=
  h.integral_pos (Set.Subset.refl _) measurableSet_Ioi (isOpen_Ioi.measure_pos volume nonempty_Ioi)

theorem power_pos : 0 < luminosity D := div_pos h.total_pos mass_pos

theorem unit : total (normalized D) = mass := by
  have ht := h.total_pos
  have hp := mass_pos
  have he (k : ℝ) : normalized D k * p k = D k*p k/luminosity D := by
    unfold normalized; ring
  simp only [total,he,integral_div]
  change total D / (total D/mass) = _
  field_simp

theorem normalize : Density (normalized D) := by
  refine ⟨fun k hk => div_pos (h.positive k hk) h.power_pos,?_⟩
  refine (h.finite.div_const (luminosity D)).congr ?_
  filter_upwards with k
  unfold normalized
  ring

omit h in
theorem normalize_quantile (hx : IsQuantile D u x) : IsQuantile (normalized D) u x := by
  refine ⟨hx.1,?_⟩
  have he (k : ℝ) : normalized D k*p k = D k*p k/luminosity D := by unfold normalized; ring
  simp only [cumulative,total,he,integral_div]
  change cumulative D x / luminosity D = u*(total D / luminosity D)
  rw [hx.2,mul_div_assoc]

theorem strict : StrictMonoOn (cumulative D) (Ici 0) := by
  intro x hx y _ hxy
  have hp := h.integral_pos (S:=Ioc x y) (fun _ hz => lt_of_le_of_lt hx hz.1) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))
  have hi := h.finite.raw
  have he := setIntegral_union (μ:=volume) (f:=fun k => D k*p k)
    (show Disjoint (Ioc 0 x) (Ioc x y) from disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁.2) measurableSet_Ioc
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (fun _ hz => lt_of_le_of_lt hx hz.1))
  rw [Ioc_union_Ioc_eq_Ioc hx hxy.le] at he
  unfold cumulative
  rw [he]
  exact lt_add_of_pos_right _ hp

theorem unique (hu : u ∈ Ioo (0:ℝ) 1) : ∃! x, IsQuantile D u x := by
  have ht : Tendsto (cumulative D) atTop (𝓝 (total D)) := by
    refine (intervalIntegral_tendsto_integral_Ioi 0 h.finite.raw tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact intervalIntegral.integral_of_le hb.le
  have hh := ht.eventually_const_lt (mul_lt_of_lt_one_left h.total_pos hu.2)
  obtain ⟨b,hb,hp⟩ := (hh.and (eventually_gt_atTop 0)).exists
  have hl : cumulative D 0 < u * total D := by
    simpa [cumulative] using mul_pos hu.1 h.total_pos
  have hc : ContinuousOn (cumulative D) (Icc 0 b) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc
      (by finiteness)).mpr (h.finite.raw.mono_set Ioc_subset_Ioi_self))
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hp.le hc
    (show u*total D ∈ Icc (cumulative D 0) (cumulative D b) from ⟨hl.le,hb.le⟩)
  refine ⟨x,⟨hx.1.lt_of_ne (by rintro rfl; exact hl.ne hx'),hx'⟩,?_⟩
  intro y hy
  exact h.strict.injOn hy.1.le hx.1 (hy.2.trans hx'.symm)

end Density

/-- Scaled energy quantile of a physical spectral density. -/
def energyQuantile (D : ℝ → ℝ) (u : ℝ) :=
  if h : ∃! x, IsQuantile D u x then h.choose else 0

theorem energy_spec (h : Density D) (hu : u ∈ Ioo (0:ℝ) 1) :
    IsQuantile D u (energyQuantile D u) := by
  rw [energyQuantile,dite_eq_left (h.unique hu)]
  exact (h.unique hu).choose_spec.1

end HawkingRadiation.Spectrum
