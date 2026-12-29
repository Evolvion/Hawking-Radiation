import HawkingRadiation.FirstOrder
import HawkingRadiation.Heat
import HawkingRadiation.Negligible

/-! # Spectral and geometric inputs at an exterior cut

The next step uses only thermal-scale data. Matching to the horizon
and the sign of the limiting core lapse are conclusions of the
first-order argument. The heat order is stated at positive heat
times, independently of the Planck average.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer Support

def HeatData (N : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → IntegrableOn (fun k => N k * k^2 * exp (-u*k^2)) (Ioi 0)

def HeatOrdered (Ns N : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → (∫ k in Ioi 0, Ns k * k^2 * exp (-u*k^2)) ≤
    ∫ k in Ioi 0, N k * k^2 * exp (-u*k^2)

/-- The heat comparison uses the correct order of the two speeds. -/
theorem thermal_speed_order (e : Exterior) {t ρ u : ℝ}
    (ht : 0 < t) (hρ : 1 < ρ) (hu : t*ρ ≤ u) :
    thermal e t u ≤ schwarzschild (t*e.Mg ρ) u := by
  have hr : ρ ≤ u/t := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  have hg := e.optical_mass_mono hρ.le (hρ.trans_le hr).le hr
  have h₀ : 0 < u := (mul_pos ht (zero_lt_one.trans hρ)).trans_le hu
  rw [thermal, schwarzschild, le_sub_comm, div_le_iff₀ h₀]
  have he : e.Mg (u/t) * t = (1-e.g (u/t))*u := by rw [Exterior.Mg]; field_simp
  linarith only [he, mul_le_mul_of_nonneg_right hg ht.le]

/-- An exterior cut moving slowly to infinity in horizon units. -/
structure Outer (e : ℕ → Exterior) (t ρ : ℕ → ℝ) (D N Ns : ℕ → ℝ → ℝ) (μ : ℝ) : Prop where
  scale : ∀ n, (e n).τ = 4*π*t n
  cold : Tendsto t atTop (𝓝 0)
  large : Tendsto ρ atTop atTop
  outside : ∀ n, 1 < ρ n
  flat : ∀ r, 0 < r → Tendsto (fun n => thermal (e n) (t n) r) atTop (𝓝 1)
  floor : ∃ h : ℝ, 0 < h ∧ ∀ᶠ n in atTop, ∀ r ∈ Icc (t n*ρ n) 1, h ≤ thermal (e n) (t n) r
  waves : Waves e t ρ D N
  model : ModelWall e t ρ Ns μ
  order : ∀ᶠ n in atTop, luminosity (Ns n) ≤ luminosity (N n)
  tail : Negligible t D N

variable {e : ℕ → Exterior} {t ρ B : ℕ → ℝ} {D N Ns : ℕ → ℝ → ℝ} {h μ : ℝ}

namespace Outer

theorem of_heat (hs : ∀ n, (e n).τ = 4*π*t n) (ht : Tendsto t atTop (𝓝 0))
    (hl : Tendsto ρ atTop atTop) (ho : ∀ n, 1 < ρ n)
    (hflat : ∀ r, 0 < r → Tendsto (fun n => thermal (e n) (t n) r) atTop (𝓝 1))
    (hb : ∀ᶠ n in atTop, 1 ≤ B n) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : ∀ᶠ n in atTop, ∀ r ∈ Icc (t n*ρ n) (B n), h ≤ thermal (e n) (t n) r)
    (hr : Tendsto (fun n => ρ n / B n^4) atTop (𝓝 0))
    (w : Waves e t ρ D N) (m : ModelWall e t ρ Ns μ)
    (hd : ∀ᶠ n in atTop, DiagonalBound (thermal (e n) (t n)) (t n) (t n*ρ n) (B n) (N n))
    (hk : ∀ᶠ n in atTop, HeatData (Ns n) ∧ HeatData (N n) ∧
      ((∀ r ≥ t n*ρ n, thermal (e n) (t n) r ≤ schwarzschild (t n*(e n).Mg (ρ n)) r) →
        HeatOrdered (Ns n) (N n))) : Outer e t ρ D N Ns μ := by
  have ha (n : ℕ) := lt_mul_of_one_lt_right (m.scale n) (ho n)
  refine ⟨hs,ht,hl,ho,hflat,⟨h,hh,?_⟩,w,m,?_,?_⟩
  · filter_upwards [hb,hf] with n hn hn' r hr'
    exact hn' r ⟨hr'.1,hr'.2.trans hn⟩
  · filter_upwards [hk] with n hn
    rw [luminosity_integral, luminosity_integral]
    exact Heat.planck_order (m.integrable n) (w.wall n) hn.1 hn.2.1
      (hn.2.2 fun _ => thermal_speed_order _ (m.scale n) (ho n))
  · refine Transfer.negligible (fun n => thermal_speed _ (m.scale n)) m.scale ha
      hb hh hh' hf m.small ?_ w.data
      (fun n => (increment_integrable (w.sphere n) (w.wall n) (t n)).aestronglyMeasurable) hd
    apply hr.congr'
    filter_upwards with n
    exact (mul_div_mul_left _ _ (m.scale n).ne').symm


variable (o : Outer e t ρ D N Ns μ)

include o

theorem inside (n : ℕ) : t n < t n*ρ n :=
  lt_mul_of_one_lt_right (o.model.scale n) (o.outside n)

theorem subseq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Outer (e ∘ φ) (t ∘ φ) (ρ ∘ φ) (D ∘ φ) (N ∘ φ) (Ns ∘ φ) μ := by
  obtain ⟨H,hH,hf⟩ := o.floor
  refine ⟨fun n => o.scale (φ n), o.cold.comp hφ, o.large.comp hφ,
    fun n => o.outside (φ n), fun _ hr => (o.flat _ hr).comp hφ,
    ⟨H,hH,hφ.eventually hf⟩, ?_, ?_, hφ.eventually o.order, ?_⟩
  · exact ⟨fun n => o.waves.data (φ n), fun n => o.waves.sphere (φ n),
      fun n => o.waves.wall (φ n)⟩
  · exact ⟨fun n => o.model.scale (φ n), fun n => o.model.mass (φ n),
      fun n => o.model.gap (φ n), o.model.radius.comp hφ, o.model.small.comp hφ,
      o.model.limit.comp hφ, fun n => o.model.solutions (φ n), fun n => o.model.measurable (φ n)⟩
  · have hh := o.tail
    unfold Negligible at hh
    exact hh.comp hφ

theorem small : Tendsto (fun n => t n * ρ n^2) atTop (𝓝 0) := by
  apply o.model.small.congr'
  filter_upwards with n
  have ht := o.model.scale n
  field_simp

theorem wall_cost : Lower (fun n => (luminosity (N n) - 1)/t n) (seriesMoment * μ) := by
  have hm : Tendsto (fun n => (luminosity (Ns n)-1)/t n) atTop (𝓝 (seriesMoment*μ)) := by
    simp_rw [luminosity_integral]
    exact o.model.cost
  apply (Lower.of_tendsto hm).mono
  filter_upwards [o.order] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (o.model.scale n).le

theorem abs_bounded {K : ℝ} (h : ∀ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ K) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (∫ k in Ioi 0, |increment (t n) (D n) (N n) k|) ≤ C := by
  refine ⟨K*(4*π) - seriesMoment*μ + 3, ?_⟩
  have hz : Tendsto (fun n => ∫ k in Ioi 0, max (-increment (t n) (D n) (N n) k) 0)
      atTop (𝓝 0) := o.tail
  filter_upwards [h,o.wall_cost (seriesMoment*μ-1) (by linarith),
    hz.eventually_lt_const zero_lt_one] with n hn hw ht
  have hi := increment_integrable (o.waves.sphere n) (o.waves.wall n) (t n)
  have hi' : IntegrableOn (fun k => max (-increment (t n) (D n) (N n) k) 0) (Ioi 0) :=
    hi.neg.sup (integrable_zero _ _ _)
  have he (v : ℝ) : |v| = v + 2 * max (-v) 0 := by
    rcases le_total 0 v with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right (neg_nonpos.mpr hx)]
      ring
    · rw [abs_of_nonpos hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  simp_rw [he]
  rw [integral_add hi (hi'.const_mul 2), integral_const_mul,
    increment_integral (o.waves.sphere n) (o.waves.wall n)]
  have hs : (luminosity (D n) - 1)/t n ≤ K * (4*π) := by
    rw [slope, Function.comp_apply, o.scale, mul_comm (4*π), div_mul_eq_div_div] at hn
    exact (div_le_iff₀ (by positivity : 0 < 4*π)).mp hn
  simp only [sub_div] at hs hw ⊢
  linarith

end Outer
end HawkingRadiation
