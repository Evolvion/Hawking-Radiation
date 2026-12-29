import HawkingRadiation.Outer

/-! # Selecting a wall from pointwise thermal flatness

Take the last crossing of g = 5/6 before B/t, or B in horizon units
when B is farther out. This elementary choice controls the wall radius
in terms of the mass seen there, with no bound on total mass.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

variable {e : Exterior} {t B ρ : ℝ}

theorem Exterior.last_crossing (e : Exterior) {b : ℝ} (hb : 1 < b)
    (hg : 5/6 < e.g b) :
    ∃ r ∈ Ioc 1 b, e.g r = 5/6 ∧ ∀ x ∈ Icc r b, 5/6 ≤ e.g x := by
  let g x := e.g (max 1 x)
  have hc : Continuous g := (show ContinuousOn e.g (Ici 1) from e.cA.mul e.cf).comp_continuous
    (continuous_const.max continuous_id) (fun x => mem_Ici.mpr (le_max_left 1 x))
  have he {x : ℝ} (hx : 1 ≤ x) : g x = e.g x := by simp [g, max_eq_right hx]
  have h₀ : g 1 = 0 := by simp [g, Exterior.g, e.horizon]
  have h₁ : 5/6 < g b := (he hb.le).symm ▸ hg
  let S := Icc 1 b ∩ (g ⁻¹' {5/6})
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hn : S.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hb.le hc.continuousOn
      (show 5/6 ∈ Icc (g 1) (g b) from ⟨by linarith,h₁.le⟩)
    exact ⟨x,hx,hx'⟩
  obtain ⟨r,⟨hr,hr'⟩,hm⟩ := hs.exists_isMaxOn hn continuous_id.continuousOn
  change g r = 5/6 at hr'
  have hr₀ := hr.1.lt_of_ne (by rintro h; rw [← h] at hr'; linarith)
  refine ⟨r,⟨hr₀,hr.2⟩,(he hr.1).symm.trans hr',?_⟩
  intro x hx
  rw [← he (hr.1.trans hx.1)]
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hx.2 hc.continuousOn
    (show 5/6 ∈ Icc (g x) (g b) from ⟨h.le,h₁.le⟩)
  have hy₀ : y ≤ r := hm (show y ∈ S from ⟨⟨hr.1.trans (hx.1.trans hy.1),hy.2⟩,hy'⟩)
  have he' := le_antisymm hx.1 (hy.1.trans hy₀)
  rw [← he',hr'] at h
  exact lt_irrefl _ h

/-- B is a large thermal radius and ρ is in horizon units. -/
structure Cut (e : Exterior) (t B ρ : ℝ) : Prop where
  scale : 0 < t
  large : 12 ≤ B
  outside : B ≤ ρ
  before : t*ρ ≤ B
  gap : 6*(t*e.Mg ρ) ≤ t*ρ
  speed : ∀ r ∈ Icc (t*ρ) B, 5/6 ≤ thermal e t r
  small : t*ρ ≤ 6/B
  ratio : (t*ρ)^2/(t*e.Mg ρ) ≤ 36/B
  far : (t*ρ)/((t*e.Mg ρ)*B^4) ≤ 6/B

theorem select_cut (ht : 0 < t) (hB : 12 ≤ B) (hs : t*B^3 ≤ 1)
    (hm : B*(1-thermal e t B) ≤ 1/B) : ∃ ρ, Cut e t B ρ := by
  have hb : 1 < B := by linarith
  have hp := zero_lt_one.trans hb
  have ht' : t < 1 := by
    have hu : 1 < B^3 := one_lt_pow₀ hb (by norm_num)
    nlinarith
  have hbt : B ≤ B/t := (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hp.le ht'.le)
  have hm' : t * e.Mg (B/t) ≤ 1/B := by
    rw [Exterior.Mg, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
    exact hm
  have hg : 5/6 < e.g (B/t) := by
    have hu : 1/B ≤ 1 := (div_le_one hp).mpr hb.le
    change B * (1 - e.g (B/t)) ≤ 1 / B at hm
    nlinarith
  obtain ⟨r,hr,he,hf⟩ := e.last_crossing (hb.trans_le hbt) hg
  let y := max r B
  have hy : B ≤ y := le_max_right _ _
  have hx : r ≤ y := le_max_left _ _
  have hy' : y ≤ B/t := max_le hr.2 hbt
  have hy₀ := hb.trans_le hy
  have hM := ((e.mass_ge_one hy₀.le).trans (e.M_le_Mg hy₀.le))
  have hM₀ := zero_lt_one.trans_le hM
  have hrM : r ≤ 6 * e.Mg y := by
    have hh := e.optical_mass_mono hr.1.le hy₀.le hx
    rw [show e.Mg r = r/6 by rw [Exterior.Mg, he]; ring] at hh
    linarith
  have hupper := (mul_le_mul_of_nonneg_left (e.optical_mass_mono hy₀.le
    (hy₀.le.trans hy') hy') ht.le).trans hm'
  have hyB : t*B^2 ≤ 1/B := by
    rw [le_div_iff₀ hp]
    linarith
  have hyB' : t*B ≤ 1/B := by nlinarith [mul_nonneg ht.le (show 0 ≤ B^2-B by nlinarith)]
  have he' : t*y ≤ 6/B := by
    rw [show 6/B = 6*(1/B) by ring]
    rcases max_choice r B with h|h
    · change y = r at h
      rw [← h] at hrM
      linarith [mul_le_mul_of_nonneg_left hrM ht.le]
    · change y = B at h
      rw [h]
      linarith [show 0 ≤ 1/B by positivity]
  refine ⟨y,ht,hB,hy,(mul_comm _ _).trans_le ((le_div_iff₀ ht).mp hy'),?_,?_,he',?_,?_⟩
  · have hh := hf y ⟨hx,hy'⟩
    rw [Exterior.Mg]
    nlinarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ t*y by have := zero_lt_one.trans hy₀; positivity)]
  · intro u hu
    exact hf _ ⟨hx.trans ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hu.1)),
      div_le_div_of_nonneg_right hu.2 ht.le⟩
  · rw [div_le_div_iff₀ (by positivity) hp]
    rcases max_choice r B with h|h
    · change y = r at h
      rw [← h] at hrM
      have hh := (le_div_iff₀ hp).mp he'
      have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ t*y from
        mul_nonneg ht.le (zero_lt_one.trans hy₀).le)
      linarith only [hl,mul_le_mul_of_nonneg_left hrM ht.le]
    · change y = B at h
      have hu := mul_le_mul_of_nonneg_left hM ht.le
      have hv := mul_le_mul_of_nonneg_left hs ht.le
      rw [h] at hu ⊢
      linarith only [hu,hv,ht]
  · have h₁ : y ≤ 6*e.Mg y * B^3 := by
      have hu : B ≤ B^3 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (show 0 ≤ B^2+B by positivity)]
      have hv := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 6*e.Mg y)
      have hw := mul_le_mul_of_nonneg_right hb.le (by positivity : 0 ≤ 6*e.Mg y)
      have hc := mul_le_mul_of_nonneg_right hM hp.le
      exact max_le (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht.le hp.le)]

end HawkingRadiation
