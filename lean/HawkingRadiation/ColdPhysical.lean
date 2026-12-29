import HawkingRadiation.LeadingCanonical
import HawkingRadiation.SpectralTests

/-! # Cold physical radiation, with no auxiliary spectral hypotheses

The canonical spherical power is obtained from the incoming and
outgoing solutions. A finite leading power selects a small wall.
Equality with one forces uniform thermal flatness on compact intervals.
The resulting first-order bound applies to every cold sequence.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform Transfer

def Cold (e : ℕ → Exterior) : Prop := Tendsto (fun n => (e n).τ) atTop (𝓝 0)

namespace Cold

variable {e : ℕ → Exterior} {B K : ℝ} (h : Cold e)
include h

theorem subseq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Cold (e ∘ φ) :=
  Tendsto.comp h hφ

theorem scaled : Tendsto (horizonScale ∘ e) atTop (𝓝 0) := by
  simpa only [zero_div,Function.comp_def,horizonScale] using Tendsto.div_const h (4*π)

theorem leading : Lower (sphericalPower ∘ e) 1 := by
  intro x hx
  by_contra hn
  have hf : ∃ᶠ n in atTop, sphericalPower (e n) ≤ x :=
    fun h' => hn (h'.mono fun _ hu => lt_of_not_ge hu)
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ,_,w⟩ := tiny_of_bounded (e := e ∘ φ) (K := x)
    ((h.subseq hφ.tendsto_atTop).scaled) (Eventually.of_forall hp)
  obtain ⟨n,hu⟩ := (w.leading x hx).exists
  exact hu.not_ge (hp (ψ n))

theorem flat (he : Tendsto (sphericalPower ∘ e) atTop (𝓝 1)) (hB : 0 < B) :
    Tendsto (fun n => thermal (e n) (horizonScale (e n)) B) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_contra hn
    have hf : ∃ᶠ n in atTop, thermal (e n) (horizonScale (e n)) B ≤ x :=
      fun h' => hn (h'.mono fun _ hu => lt_of_not_ge hu)
    obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
    have hw := (h.subseq hφ.tendsto_atTop).scaled
    have hs := he.comp hφ.tendsto_atTop
    obtain ⟨ψ,hψ,w⟩ := tiny_of_bounded (e := e ∘ φ) (K := 2) hw
      ((hs.eventually_lt_const one_lt_two).mono fun _ hh => hh.le)
    let θ := min 1 ((1-x)/2)
    have hθ : θ ∈ Ioc (0:ℝ) 1 := ⟨lt_min zero_lt_one (by linarith),min_le_left _ _⟩
    apply w.no_slow_slab (hs.comp hψ.tendsto_atTop) hB hθ
    filter_upwards [(hw.comp hψ.tendsto_atTop).eventually_lt_const hB] with n hh
    refine thermal_defect _ hh hθ.1.le ?_
    simp only [Function.comp_apply]
    linarith only [hp (ψ n),show θ ≤ (1-x)/2 from min_le_right _ _]
  · intro x hx
    filter_upwards [h.scaled.eventually_lt_const hB] with n hn
    exact ((thermal_speed _ (horizonScale_pos _)).le hn).trans_lt hx

/-- Uniform in the radius, including for varying test points. -/
theorem compact_flat (he : Tendsto (sphericalPower ∘ e) atTop (𝓝 1))
    {L U ε : ℝ} (hL : 0 < L) (hu : L ≤ U) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc L U, |thermal (e n) (horizonScale (e n)) r - 1| < ε := by
  have hp := hL.trans_le hu
  have hh := ((h.flat he hp).const_sub 1).const_mul U
  rw [sub_self,mul_zero] at hh
  filter_upwards [hh.eventually_lt_const (mul_pos hL hε),h.scaled.eventually_lt_const hL]
    with n hn ht r hr
  have hv := ht.trans_le hr.1
  have hm := Far.mass_mono (e n) (horizonScale_pos _) hv (ht.trans_le hu) hr.2
  have hk := (thermal_speed (e n) (horizonScale_pos _)).le hv
  rw [abs_of_nonpos (sub_nonpos.mpr hk),neg_sub]
  apply lt_of_mul_lt_mul_left _ (hL.trans_le hr.1).le
  exact (hm.trans_lt hn).trans_le (mul_le_mul_of_nonneg_right hr.1 hε.le)

theorem thermal_sequence (he : Tendsto (sphericalPower ∘ e) atTop (𝓝 1)) :
    ThermalSequence e (horizonScale ∘ e) (exteriorSpectrum ∘ e) :=
  ⟨fun n => exteriorRadiation (e n),h.scaled,fun _ hr => h.flat he hr⟩


theorem near (hk : ∀ᶠ n in atTop, slope e (sphericalPower ∘ e) n ≤ K) :
    Tendsto (sphericalPower ∘ e) atTop (𝓝 1) := by
  have hh := (Tendsto.const_mul K h).add_const 1
  rw [mul_zero,zero_add] at hh
  apply h.leading.squeeze hh
  filter_upwards [hk] with n hn
  rw [slope,div_le_iff₀ (e n).temperature.1] at hn
  exact sub_le_iff_le_add.mp hn

theorem first_order : Lower (slope e (sphericalPower ∘ e)) sigmaStar := by
  intro x hx
  by_contra hn
  have hf : ∃ᶠ n in atTop, slope e (sphericalPower ∘ e) n ≤ x :=
    fun h' => hn (h'.mono fun _ hu => lt_of_not_ge hu)
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
  have hc := h.subseq hφ.tendsto_atTop
  have hh := hc.near (K := x) (Eventually.of_forall hp)
  obtain ⟨n,hu⟩ := ((hc.thermal_sequence hh).first_order x hx).exists
  exact hu.not_ge (hp n)

theorem total {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, sphericalPower (e n) ≤ P n) :
    Lower (slope e P) sigmaStar := by
  apply h.first_order.mono
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem spherical_limit {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, sphericalPower (e n) ≤ P n)
    (he : Tendsto (slope e P) atTop (𝓝 sigmaStar)) :
    Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar) := by
  apply h.first_order.squeeze he
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem rigidity (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) :
    CoreLimit e (horizonScale ∘ e) ∧ VisibleMass e (horizonScale ∘ e) muStar ∧
    Spectrum.SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar := by
  have hw := h.near
    ((he.eventually_lt_const (show sigmaStar < sigmaStar+1 by linarith)).mono fun _ h' => h'.le)
  have s := h.thermal_sequence hw
  exact ⟨s.core he,s.visible he,s.spectrum he fun n => physical_nonneg (e n)⟩

theorem total_spectrum {E : ℕ → ℝ → ℝ}
    (hle : ∀ n k, 0 < k → exteriorSpectrum (e n) k ≤ E n k)
    (hi : ∀ n, FinitePower (E n))
    (he : Tendsto (slope e (luminosity ∘ E)) atTop (𝓝 sigmaStar)) :
    Spectrum.SpectralLimit (fun n => (e n).τ) E muStar AStar := by
  have hp : ∀ᶠ n in atTop, sphericalPower (e n) ≤ luminosity (E n) := by
    filter_upwards with n
    rw [sphericalPower,luminosity_integral,luminosity_integral]
    apply integral_mono_ae (exteriorSpectrum_integrable _) (hi n)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact mul_le_mul_of_nonneg_right (hle n k hk) (weight_pos hk).le
  have hm := h.spherical_limit hp he
  have hw := h.near
    ((hm.eventually_lt_const (show sigmaStar < sigmaStar+1 by linarith)).mono fun _ h' => h'.le)
  exact (h.thermal_sequence hw).total_spectrum (fun n => physical_nonneg (e n)) hle hi he

end Cold
end HawkingRadiation
