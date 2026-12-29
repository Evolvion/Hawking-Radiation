import HawkingRadiation.OutgoingModel

/-! # A uniform bound on the expanding frequency band -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall.Window
open HawkingRadiation.Uniform Transfer

open Transfer.Far
variable {e : Exterior} {t ρ k B : ℝ}

theorem difference (h : Window e t ρ) (hk : 0 < k) (hi : 2*√t ≤ k)
    (hB : B ∈ Icc (t*ρ) (reach t)) :
    |actual e t ρ k - model e t ρ k| ≤ (1+diskC) *
      (4 * comparison (1/2) k B * (Far.mass e t B - t*e.Mg ρ) +
        farFactor k B * (Far.mass e t B / B)) := by
  obtain ⟨P,ho,hP⟩ := h.data.waves k hk
  obtain ⟨w,hw⟩ := h.data.reflect_wave k
  have hc := model_mass h.positive h.cut h.mass
  obtain ⟨sol⟩ := hc.wall k hk
  have he : t*e.Mg ρ = Far.mass e t (t*ρ) := by
    rw [Far.mass_eq _ h.positive,mul_div_cancel_left₀ _ h.positive.ne']
  rw [hP,← sol.density]
  exact absolute_of_bound hw ho sol.reflecting sol.outgoing h.positive hk h.above hB.1
    he hc.gap (by norm_num) le_rfl (fun r hr => h.floor ⟨hr.1,hr.2.trans hB.2⟩)
    (h.bounded ho hw hk hi)

private theorem comparison_bound (hk : 0 < k) :
    4 * comparison (1/2) k (min 1 (1/k)) +
      farFactor k (min 1 (1/k)) / min 1 (1/k) ≤ 1000*(k + 1/k^2) := by
  rcases le_total k 1 with hl|hl
  · rw [min_eq_left ((one_le_div hk).mpr hl)]
    have he := comparison_mono (by norm_num : (0:ℝ) < 1/2) zero_lt_one hk hl
    have hu : comparison (1/2) 1 1 = 180 := by norm_num [comparison,driveBound]
    rw [hu] at he
    have hv : 1 ≤ 1/k^2 := (one_le_div (by positivity)).mpr
      (by simpa using pow_le_pow_left₀ hk.le hl 2)
    have hf : 1/k ≤ 1/k^2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    unfold farFactor
    rw [mul_one,div_one]
    simp only [div_eq_mul_inv] at hf hv ⊢
    linarith only [he,hv,hf,hk]
  rw [min_eq_right ((div_le_one hk).mpr hl)]
  have he : comparison (1/2) k (1/k) = 180*k := by
    unfold comparison driveBound
    field_simp
    ring
  rw [he,farFactor,mul_one_div_cancel hk.ne']
  norm_num
  have hv : 0 < (k^2)⁻¹ := by positivity
  linarith

def densityC (ρ : ℝ) := (1+diskC)*3000 + 20*ρ

theorem band_top (h : Window e t ρ) (hi : k ∈ Inner.band 2 t) : k*(t*ρ) ≤ 1/2 :=
  (mul_le_mul_of_nonneg_right hi.2 (h.positive.trans h.above).le).trans h.top

theorem density_bound (h : Window e t ρ) (hk : 0 < k) (hi : k ∈ Inner.band 2 t) :
    |actual e t ρ k - 1| ≤ densityC ρ*t*(k+1/k^2) := by
  let B := min 1 (1/k)
  have ht := h.positive
  have hρ := h.pos
  have ha := h.band_top hi
  have hb : t*ρ ≤ B := le_min h.inside ((le_div_iff₀ hk).mpr (by linarith))
  have hl : B ≤ 1 := min_le_left _ _
  have hp := h.above.trans_le hb
  have hB := ht.trans hp
  have hu := (Far.mass_mono e ht hp h.time hl).trans h.mass_top
  have hc := comparison_nonneg hk hB (by norm_num : (0:ℝ) < 1/2)
  have hf := farFactor_nonneg hk hB
  have hm := (model_mass ht h.cut h.mass).mass
  have hd := diskC_pos
  have hh : |actual e t ρ k - model e t ρ k| ≤
      (1+diskC) * (1000*(k + 1/k^2)*(3*t)) := by
    refine (h.difference hk hi.1 ⟨hb,hl.trans h.long⟩).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ 4 * comparison (1/2) k B * (3*t) + farFactor k B * (3*t/B) :=
        add_le_add (mul_le_mul_of_nonneg_left ((sub_le_self _ hm).trans hu) (by positivity))
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu hB.le) hf)
      _ = (4*comparison (1/2) k B + farFactor k B/B) * (3*t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (comparison_bound hk) (by positivity)
  have he := (abs_sub_le (actual e t ρ k) (model e t ρ k) 1).trans
    (add_le_add hh (h.model_bound hk (by linarith)))
  unfold densityC
  linarith only [he,show 0 ≤ ρ*t*(1/k^2) by positivity]

end HawkingRadiation.FixedWall.Window
