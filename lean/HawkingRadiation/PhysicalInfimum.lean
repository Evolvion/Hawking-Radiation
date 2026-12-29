import HawkingRadiation.ColdMass
import HawkingRadiation.Infimum
import HawkingRadiation.AngularSeries

/-! # The uniform first-order floor at prescribed temperature

Pass from all cold sequences to the infimum. The physical s-wave
bound controls any additional nonnegative modes. The only upper
comparison needed for sharpness is the explicit smooth family.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {P : Exterior → ℝ} {x : ℝ}

theorem uniform_slope (hx : x < sigmaStar) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ e : Exterior, e.τ = τ → 1 + x*τ < sphericalPower e := by
  by_contra hn
  have hf : ∃ᶠ τ in 𝓝[>] (0:ℝ), ∃ e : Exterior, e.τ = τ ∧ sphericalPower e ≤ 1 + x*τ := by
    intro hh
    apply hn
    filter_upwards [hh] with τ hτ e he
    exact lt_of_not_ge fun h' => hτ ⟨e,he,h'⟩
  obtain ⟨τ,hτ,hh⟩ := exists_seq_forall_of_frequently hf
  choose e ht hp using hh
  have hc : Cold e := by
    unfold Cold
    simp only [ht]
    exact (tendsto_nhdsWithin_iff.mp hτ).1
  obtain ⟨n,h⟩ := (hc.first_order x hx).exists
  rw [slope, Function.comp_apply, lt_div_iff₀ (e n).temperature.1,ht] at h
  linarith only [h,hp n]

/-- A numerical slope certified for all sufficiently cold exteriors. -/
theorem cold_floor : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ e : Exterior, e.τ = τ →
    1+2.93987*τ < sphericalPower e :=
  uniform_slope sigmaStar_enclosure.1

theorem leastPower_bounds (hp : ∀ e, Layer.Smooth e → sphericalPower e ≤ P e) (hx : x < sigmaStar) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), 1+x*τ ≤ leastPower P τ ∧ leastPower P τ ≤ P (reference τ) := by
  filter_upwards [uniform_slope hx, reference_mem P] with τ hh hr
  have hb : ∀ p ∈ powers P τ, 1+x*τ ≤ p := by
    rintro _ ⟨e,he,ht,rfl⟩
    exact (hh e ht).le.trans (hp e he)
  exact ⟨le_csInf ⟨_,hr⟩ hb,csInf_le ⟨_,fun _ => hb _⟩ hr⟩

theorem leastPower_slope (hp : ∀ e, Layer.Smooth e → sphericalPower e ≤ P e)
    (hx : x < sigmaStar) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), x < (leastPower P τ-1)/τ := by
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  filter_upwards [leastPower_bounds hp hy',self_mem_nhdsWithin] with τ hh hτ
  exact hy.trans_le ((le_div_iff₀ (show 0 < τ from hτ)).mpr (by linarith [hh.1]))

theorem angular_floor (Γ : Exterior → Angular.Spectrum) (hx : x < sigmaStar) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), x < (leastPower (Angular.totalP Γ) τ-1)/τ :=
  leastPower_slope (fun e _ => Angular.total_ge Γ e) hx

theorem leastPower_sharp (hp : ∀ e, Layer.Smooth e → sphericalPower e ≤ P e)
    (hr : Tendsto (fun τ => (P (reference τ)-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar)) :
    Tendsto (fun τ => (leastPower P τ-1)/τ) (𝓝[>] 0) (𝓝 sigmaStar) := by
  refine tendsto_order.mpr ⟨fun _ hx => leastPower_slope hp hx,?_⟩
  intro y hy
  filter_upwards [leastPower_bounds hp sigmaStar_pos,hr.eventually_lt_const hy,self_mem_nhdsWithin]
    with τ hh hu hτ
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub hh.2 (le_refl 1)) (le_of_lt (show 0 < τ from hτ))) hu

end HawkingRadiation
