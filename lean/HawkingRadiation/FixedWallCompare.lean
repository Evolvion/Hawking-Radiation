import HawkingRadiation.FixedWallLimit

/-! # Reduction to the inner wave

All contributions of the exterior reflecting problem have the required
sign up to a controlled error, first at logarithmic order and then at
quadratic order. The remaining estimates concern the difference between
the transmitted spectrum and its own reflecting wall.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform ReferenceWave.Outer Density Support

def loss (e : Exterior) (t ρ : ℝ) := sphericalPower e - power e t ρ

def lossChange (e : Exterior) (t ρ : ℝ) :=
  loss e t ρ - loss (reference e.τ) t ρ

def residual (e : Exterior) (t ρ π₀ : ℝ) :=
  lossChange e t ρ - (inner ρ π₀ t e - inner ρ π₀ t (reference e.τ))

def early (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    leading (e n) (t n) - leading (reference (e n).τ) (t n) ≤
      lossChange (e n) (t n) ρ + K*(t n)^2*scaleLog (t n)

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ π₀ : ℝ}

def gain (e : Exterior) (t ρ : ℝ) := power e t ρ - luminosity (model e t ρ)

theorem shift_gain (hρ : 60 ≤ ρ) (c : CoreLimit e t)
    (hm : ∀ᶠ n in atTop, (e n).Mg ρ ≤ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      gain (e n) (t n) ρ-shift (e n) (t n) ρ ≤ K*(t n)^2*scaleLog (t n) := by
  have hp : 0 < ρ := by linarith
  refine ⟨ρ*3*|integratedVariation| + 24*ρ^3,by positivity,?_⟩
  have ht := cold_scale c.cold c.scale
  have hu := c.cold.mul_const ρ
  rw [zero_mul] at hu
  filter_upwards [ht.eventually (reference_model hρ),c.log_one,hu.eventually_lt_const zero_lt_one,
    c.cold.eventually_lt_const zero_lt_one,hm] with n hn hl ha hh hm'
  have ht' := scale_pos c.scale n
  have hb := hn.1.trans (by norm_num : (2:ℝ) ≤ 3)
  have he := finite_difference ht' ha.le hρ hm' hb
  have hr : 1 ≤ ρ := by linarith
  have h₁ := ((e n).mass_ge_one hr).trans ((e n).M_le_Mg hr)
  have h₂ := ((reference (e n).τ).mass_ge_one hr).trans ((reference (e n).τ).M_le_Mg hr)
  have h₃ : |(e n).Mg ρ-(reference (e n).τ).Mg ρ| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have h₄ : ρ*|(e n).Mg ρ-(reference (e n).τ).Mg ρ| *scaleLog (t n)*|integratedVariation| +
      24*t n*ρ^3 ≤ (ρ*3*|integratedVariation| + 24*ρ^3)*scaleLog (t n) := by
    have hu := zero_lt_one.trans_le hl
    linarith only [mul_le_mul_of_nonneg_right h₃
      (by positivity : 0 ≤ ρ*scaleLog (t n)*|integratedVariation|),
      mul_le_mul_of_nonneg_right (hh.le.trans hl) (show 0 ≤ ρ^3 by positivity)]
  have he' := (le_div_iff₀ (sq_pos_of_pos ht')).mp (abs_le.mp (he.trans h₄)).1
  unfold gain shift power
  rw [← hn.2 _ ht']
  linarith only [he']

theorem shift_coarse (hρ : 60 ≤ ρ) (c : CoreLimit e t)
    (hm : ∀ᶠ n in atTop, (e n).Mg ρ ≤ 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, -shift (e n) (t n) ρ ≤ K*(t n)^2*scaleLog (t n) := by
  obtain ⟨K,hK,hh⟩ := shift_gain hρ c hm
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,hm] with n hn hm'
  have hg : 0 ≤ gain (e n) (t n) ρ := sub_nonneg.mpr (order (scale_pos c.scale n) hρ hm')
  linarith only [hg,hn]

theorem coarse (hρ : 60 ≤ ρ) (c : CoreLimit e t)
    (hm : ∀ᶠ n in atTop, (e n).Mg ρ ≤ 3) (hw : early e t ρ) :
    Coarse e t sphericalPower ρ := by
  obtain ⟨B,hB,hb⟩ := shift_coarse hρ c hm
  obtain ⟨C,hC,hc⟩ := hw
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc] with n hn hh
  unfold shift at hn
  unfold leading lossChange loss at hh
  unfold atCut cost
  simp only [mul_sub,mul_add,← mul_div_assoc] at hh ⊢
  linarith only [hn,hh]

theorem difference (hρ : 60 ≤ ρ) (c : CoreLimit e t) (hr : CutRate e t ρ)
    (hw : Lower (fun n => residual (e n) (t n) ρ π₀/(t n)^2) 0) :
    WaveDifference e t sphericalPower ρ (fun n => inner ρ π₀ (t n) (e n))
      (fun n => inner ρ π₀ (t n) (reference (e n).τ)) := by
  have hh := (shift_lower c hρ hr).add hw
  rw [zero_add] at hh
  apply hh.mono
  filter_upwards with n
  unfold shift residual lossChange loss
  rw [← add_div]
  exact le_of_eq (by ring)

theorem leading_difference (hρ : 60 ≤ ρ) (c : CoreLimit e t) (hr : CutRate e t ρ)
    (hw : Lower (fun n => residual (e n) (t n) ρ π₀/t n) 0) :
    leadingError e t sphericalPower ρ π₀ := by
  have hz : Lower (fun n => shift (e n) (t n) ρ/t n) 0 := by
    intro x hx
    filter_upwards [shift_lower c hρ hr (-1) (by norm_num),
      c.cold.eventually_lt_const (neg_pos.mpr hx)] with n hn ht
    have hu := scale_pos c.scale n
    rw [lt_div_iff₀ (sq_pos_of_pos hu)] at hn
    rw [lt_div_iff₀ hu]
    nlinarith
  have hh := hz.add hw
  rw [zero_add] at hh
  apply hh.mono
  filter_upwards with n
  unfold shift residual lossChange loss refs
  rw [← add_div]
  exact le_of_eq (by ring)

theorem cut_comparison (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ)
    (hc : early e (horizonScale ∘ e) ρ)
    (hw : Lower (fun n => residual (e n) (horizonScale (e n)) ρ π₀/(horizonScale (e n))^2) 0) :
    CutComparison e ρ π₀ := by
  have hm := (h.mass hρ).eventually_lt_const (by linarith [muStar_lt_two] : muStar < 3)
  have he := coarse hρ h.core (hm.mono fun _ hu => hu.le) hc
  exact ⟨he,difference hρ h.core (h.core.cut_rate h he) hw⟩

end HawkingRadiation.FixedWall
