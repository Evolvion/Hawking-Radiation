import HawkingRadiation.SlabPlanck
import HawkingRadiation.Far
import HawkingRadiation.Saturation

/-! # Equality of the slope forces equality of the visible masses

The optical mass is nondecreasing. An excess at any thermal radius B
therefore forces the entire interval [B,2B] to be slower than the
Schwarzschild wall by a definite amount. Its Planck cost is linear
in the excess, uniformly in the wall radius.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer Heat Heat.Slab

private theorem inv_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y-x ≤ x⁻¹-y⁻¹ := by
  have hp := hx.trans_le hxy
  have hh : x⁻¹-y⁻¹ = (y-x)/(x*y) := by field_simp
  rw [hh,le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hxy)
    ((mul_le_of_le_one_right hx.le hy).trans (hxy.trans hy))

theorem visible_slab (e : Exterior) {B a t m : ℝ} (ht : 0 < t) (ha : t < a)
    (hB : 0 < B) (ha' : a ≤ B/2) (hm : m = Far.mass e t a) (hg : 6*m ≤ a) :
    SlowSlab a B ((Far.mass e t B - m)/(2*B)) (fun r => (schwarzschild m r)⁻¹)
      (fun r => (thermal e t r)⁻¹) := by
  have h₀ := ht.trans ha
  have hb : a ≤ B := by linarith
  have hm₀ := hm.trans_gt (Far.mass_pos e ht ha)
  have hma : m < a := by linarith
  have ht' := thermal_speed e ht
  have hs := Schwarzschild.speed hm₀.le
  let θ := (Far.mass e t B - m)/(2*B)
  have hθ : 0 ≤ θ := div_nonneg
    (sub_nonneg.mpr (hm.le.trans (Far.mass_mono e ht ha (ha.trans_le hb) hb))) (by positivity)
  have hθ' : θ ≤ 1 := by
    rw [show θ = _ from rfl,div_le_iff₀ (by positivity)]
    unfold Far.mass
    linarith [mul_pos hB (ht'.pos (ha.trans_le hb))]
  have hc {g : ℝ → ℝ} {l : ℝ} (hu : Speed g l) (hl : l < a) :
      ContinuousOn (fun r => (g r)⁻¹) (Ici a) :=
    fun r hr => ((hu.diff (hl.trans_le hr)).continuousAt.inv₀
      (hu.pos (hl.trans_le hr)).ne').continuousWithinAt
  have hc' (r : ℝ) : changeSpeed B θ r ≤ θ :=
    mul_le_of_le_one_right hθ (bump_bounds B r).2
  refine ⟨h₀,ha',hθ,hc hs hma,hc ht' ha,?_,?_,?_⟩
  · intro r hr
    rw [one_le_inv₀ (hs.pos (hma.trans_le hr))]
    exact hs.le (hma.trans_le hr)
  · intro r hr
    have hr' : a ≤ r := hr
    have hp := h₀.trans_le hr'
    have h₁ : (schwarzschild m r)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (hs.pos (hma.trans_le hr))]
      unfold schwarzschild
      linarith [(div_le_iff₀ hp).mpr (show m ≤ 1/2*r by linarith)]
    linarith only [h₁,hc' r,hθ']
  intro r hr
  have hp := h₀.trans_le hr
  have hm' := hm.le.trans (Far.mass_mono e ht ha (ha.trans_le hr) hr)
  have hh : r * (schwarzschild m r - thermal e t r) = Far.mass e t r - m := by
    unfold schwarzschild Far.mass; field_simp; ring
  have hxy : thermal e t r ≤ schwarzschild m r := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right (hh.symm ▸ sub_nonneg.mpr hm') hp
  rw [add_comm,← le_sub_iff_add_le]
  apply le_trans _ (inv_gap (ht'.pos (ha.trans_le hr)) hxy (hs.le (hma.trans_le hr)))
  by_cases hr' : r ∈ Icc B (2*B)
  · refine (hc' r).trans ?_
    apply le_of_mul_le_mul_left _ hp
    rw [hh]
    have hu := Far.mass_mono e ht (ha.trans_le hb) (ha.trans_le hr) hr'.1
    have h₁ : 2*B*θ = Far.mass e t B - m := mul_div_cancel₀ _ (by positivity)
    linarith only [hu,h₁,mul_le_mul_of_nonneg_right hr'.2 hθ]
  · rw [changeSpeed,bump_zero hB hr',mul_zero]
    exact sub_nonneg.mpr hxy

namespace Comparison

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A μ : ℝ}

/-- No auxiliary slow-slab spectrum or quantitative order is assumed. -/
theorem visible_of_equality (c : Comparison e t d ρ R D N Ns A μ)
    (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar))
    (h : ∀ᶠ n in atTop,
      Represents (t n*ρ n) (fun r => (thermal (e n) (t n) r)⁻¹) (diagonal (N n)) ∧
      Represents (t n*ρ n) (fun r => (schwarzschild (t n*(e n).Mg (ρ n)) r)⁻¹)
        (diagonal (Ns n))) : VisibleMass e t μ := by
  rw [c.visible_iff]
  intro B hB
  obtain ⟨C,hC,hg⟩ := planck_gain hB
  have hu := (c.wall_saturation he).const_mul (2*B/C)
  rw [mul_zero] at hu
  have ha := c.model.radius.eventually_lt_const (half_pos hB)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [ha] with n hn
    have ht := c.scales.positive n
    have hr := c.scales.inside n
    have hb : t n * ρ n ≤ B := (show t n * ρ n < B/2 from hn).le.trans (by linarith)
    exact div_nonneg (sub_nonneg.mpr (Far.mass_mono _ ht hr (hr.trans_le hb) hb)) ht.le
  filter_upwards [ha,h] with n hn hh
  have ht := c.scales.positive n
  have hm : t n*(e n).Mg (ρ n) = Far.mass (e n) (t n) (t n*ρ n) := by
    rw [Far.mass_eq _ ht,mul_div_cancel_left₀ _ ht.ne']
  have hs := visible_slab (e n) ht (c.scales.inside n) hB hn.le hm (c.model.gap n)
  have hw := hg hs hh.2 hh.1 (c.model.integrable n) (c.waves.wall n)
  rw [← luminosity_integral,← luminosity_integral,hm] at hw
  field_simp at hw ⊢
  linarith only [hw]

end Comparison
end HawkingRadiation
