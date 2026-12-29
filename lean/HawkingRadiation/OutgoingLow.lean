import HawkingRadiation.OutgoingWindow

/-! # Two diagonal resolvent bounds at the bottom of the spectrum -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall.Window
open HawkingRadiation.Uniform Density Transfer

variable {e : Exterior} {t ρ k : ℝ}

private theorem min_pole {s y : ℝ} (hk : 0 < k) (hs : 0 < s) (hy : 5/6 ≤ y) :
    min 1 (s^2/k^2) ≤ 4*s^2*y^2/(k^2+s^2) := by
  have hh : 2 ≤ 4*y^2 := by nlinarith
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_add]
  have h₁ := (le_div_iff₀ (sq_pos_of_pos hk)).mp (min_le_right 1 (s^2/k^2))
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left 1 (s^2/k^2)) (sq_nonneg s)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hh (sq_nonneg s)]

private theorem low_bound {y N : ℝ} (ht : 0 < t) (hk : 0 < k) (hn : 0 < N)
    (hy : 5/6 ≤ y) (hi : k ≤ 2*√t) :
    Inner.pole t k * (N * weight k) ≤
      4*t*(2*√t)^2 * (k^2*N*y^2/(k^2+(2*√t)^2)) +
      4*(t^2)^2 * (k^2*N*y^2/(k^2+(t^2)^2)) := by
  have he := min_pole hk (show 0 < 2*√t by positivity) hy
  rw [min_eq_left ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ hk.le hi 2))] at he
  have hf := min_pole hk (sq_pos_of_pos ht) hy
  have he' : Inner.pole t k ≤
      t * (4*(2*√t)^2*y^2/(k^2+(2*√t)^2)) + 4*(t^2)^2*y^2/(k^2+(t^2)^2) := by
    rw [Inner.pole,show t^4=(t^2)^2 by ring]
    exact add_le_add (le_mul_of_one_le_right ht.le he) hf
  have hp : 0 ≤ Inner.pole t k := by unfold Inner.pole; positivity
  exact (mul_le_mul he' (mul_le_mul_of_nonneg_left (Negligible.weight_le hk) hn.le)
    (mul_nonneg hn.le (weight_pos hk).le) (hp.trans he')).trans_eq (by ring)

theorem low (h : Window e t ρ) :
    0 ≤ Inner.low 2 t (actual e t ρ) ∧
    Inner.low 2 t (actual e t ρ) ≤ (64*π*√t + 32*π*t)*t^2 := by
  have ht := h.positive
  have hs : 0 < 2*√t := by positivity
  have hl : 0 < t^2 := by positivity
  have hb := h.inside.trans h.long
  constructor
  · apply setIntegral_nonneg measurableSet_Ioc
    intro k hk
    have hu := h.data.pos hk.1
    have hw := weight_pos hk.1
    unfold Inner.pole
    positivity
  choose w hw using h.data.reflect_wave
  let f (z k : ℝ) := k^2*actual e t ρ k*(w k).u (reach t)^2/(k^2+z^2)
  have hc (z : ℝ) (hz : 0 < z) : IntegrableOn (f z) (Ioi 0) ∧
      (∫ k in Ioi 0, f z k) ≤ π/(2*z*reach t^2) :=
    h.data.fatou hz hb (φ := fun k => (w k).u (reach t)) (fun k _ => ⟨_, hw k, rfl⟩)
  let F (k : ℝ) := 4*t*(2*√t)^2*f (2*√t) k + 4*(t^2)^2*f (t^2) k
  have h₁ := hc _ hs
  have h₂ := hc _ hl
  have hf : IntegrableOn F (Ioi 0) :=
    (h₁.1.const_mul _).add (h₂.1.const_mul _)
  have ha : Ioc 0 (2*√t) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  unfold Inner.low
  by_cases hi : IntegrableOn (fun k => Inner.pole t k * (actual e t ρ k * weight k))
      (Ioc 0 (2*√t))
  · calc
      _ ≤ ∫ k in Ioc 0 (2*√t), F k := by
        apply setIntegral_mono_on hi (hf.mono_set ha) measurableSet_Ioc
        intro k hk
        exact low_bound ht hk.1 (h.data.pos hk.1) (h.low_field (hw k) hk.1 hk.2) hk.2
      _ ≤ ∫ k in Ioi 0, F k := by
        apply setIntegral_mono_set hf _ (Eventually.of_forall ha)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
        have hp := h.data.pos hk
        unfold F f
        positivity
      _ ≤ 4*t*(2*√t)^2*(π/(2*(2*√t)*reach t^2)) +
          4*(t^2)^2*(π/(2*t^2*reach t^2)) := by
        unfold F
        rw [integral_add (h₁.1.const_mul _) (h₂.1.const_mul _),
          integral_const_mul, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h₁.2 (by positivity))
          (mul_le_mul_of_nonneg_left h₂.2 (by positivity))
      _ = _ := by
        rw [reach_sq ht]
        field_simp
        ring
  · rw [integral_undef hi]
    positivity

end HawkingRadiation.FixedWall.Window
