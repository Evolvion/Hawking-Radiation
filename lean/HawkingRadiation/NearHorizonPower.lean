import HawkingRadiation.NearHorizonSpectrum
import HawkingRadiation.NearHorizonInterface
import HawkingRadiation.ExteriorClass
import HawkingRadiation.ChargedFamily

/-! # Smooth recovery of the sharp-interface spherical power

The admissible exteriors have precisely the prescribed temperature.
The comparison with the charged power is a corollary conditional only
on a strict sign for the two specified scalar scattering integrals.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.NearHorizon

open Transfer HawkingRadiation.Uniform Response

theorem family_adm (n : ℕ) :
    Tendsto (family n).M atTop (𝓝 (outsideMass n)) := by
  have hh : Tendsto (fun r : ℝ => ν/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu := hh.const_sub (outsideMass n)
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop (R+width n)] with r hr
  have hp := (add_pos R_pos (width_pos n)).trans_le hr
  rw [Exterior.M,(family_tail n hr).1,tailSpeed]
  field_simp
  ring

theorem family_asymptotic (n : ℕ) : (family n).asymptotic :=
  ⟨(family_smooth n).outside,_,family_adm n⟩

theorem power_bound (n : ℕ) {k : ℝ} (hk : 0 < k) :
    ‖exteriorSpectrum (family n) k * weight k‖ ≤ f₀ k / (4*t^2*(π^4/15)) := by
  let hm := modes (family n)
  have he : exteriorSpectrum (family n) k ≤ 1/(4*k^2*t^2) := by
    rw [spectrum_eq (family_temp n) hk,← value_eq t_pos hk]
    exact (value_bounds (hm.out hk) (hm.inc hk) t_pos hk wall_gt).2
  rw [Real.norm_of_nonneg (mul_nonneg (physical_nonneg _ _ hk) (weight_pos hk).le)]
  refine (mul_le_mul_of_nonneg_right he (weight_pos hk).le).trans_eq ?_
  unfold weight Spectrum.p f₀
  have := t_pos
  have := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  field_simp

theorem power_tendsto : Tendsto (sphericalPower ∘ family) atTop (𝓝 sharpPower) := by
  simp only [Function.comp_def,sphericalPower,sharpPower,luminosity_integral]
  refine tendsto_integral_of_dominated_convergence (fun k => f₀ k / (4*t^2*(π^4/15)))
    (fun n => (exteriorSpectrum_integrable (family n)).1)
    (integrable_f₀.div_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using power_bound n hk
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using
    (spectrum_tendsto hk).mul_const (weight k)

theorem sharp_integrable : FinitePower sharpSpectrum := by
  refine (integrable_f₀.div_const (4*t^2*(π^4/15))).mono' ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n => (exteriorSpectrum_integrable (family n)).1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using
      (spectrum_tendsto hk).mul_const (weight k)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact le_of_tendsto ((spectrum_tendsto hk).mul_const (weight k)).norm
    (.of_forall fun n => power_bound n hk)

theorem infimum_le_sharp : classPower Exterior.asymptotic sphericalPower τ ≤ sharpPower := by
  refine ge_of_tendsto power_tendsto (.of_forall fun n => ?_)
  refine csInf_le ⟨0,?_⟩ ⟨family n,family_asymptotic n,family_temp n,rfl⟩
  rintro _ ⟨e,_,_,rfl⟩
  exact Angular.sphere_nonneg e

/-- A strict bound for the discontinuous interface produces a smooth
witness at fixed temperature, with the full asymptotic conditions. -/
theorem witness_of_lt {p : ℝ} (hp : sharpPower < p) :
    ∃ e : Exterior, Layer.Smooth e ∧ e.asymptotic ∧ e.τ = 9/10 ∧ sphericalPower e < p := by
  obtain ⟨n,hn⟩ := (power_tendsto.eventually_lt_const hp).exists
  exact ⟨family n,family_smooth n,family_asymptotic n,family_temp n,hn⟩

theorem charged_comparison (h : sharpPower < Charged.power (9/10)) :
    classPower Exterior.asymptotic sphericalPower (9/10) < Charged.power (9/10) ∧
    ∃ e : Exterior, Layer.Smooth e ∧ e.asymptotic ∧ e.τ = 9/10 ∧
      sphericalPower e < sphericalPower (Charged.exterior (9/10)) :=
  ⟨infimum_le_sharp.trans_lt h,witness_of_lt h⟩

end HawkingRadiation.NearHorizon
