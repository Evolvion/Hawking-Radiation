import HawkingRadiation.StabilityOuterPressure

/-! # Finite exterior stability from a single score deficit

The actual radial pressure, the lapse defect, the mass defect and the
integrated stress residual on [6,ρ] are all bounded linearly by η.
The common constant depends only on the chosen observation radius.
-/

open Filter MeasureTheory Real Set
noncomputable section

namespace HawkingRadiation.Stability
open Fixed

variable {e : Exterior} {l ρ η r : ℝ}

def outerConstant (ρ : ℝ) : ℝ := 300000*ρ^3

theorem outerConstant_pos (hρ : 60 ≤ ρ) : 0 < outerConstant ρ := by
  have hp : 0 < ρ := by linarith
  unfold outerConstant
  positivity

namespace Outer

theorem mass_span (hm : e.Mg ρ - e.M 6 ≤ 20000*ρ^2*η)
    {x y : ℝ} (hx : 6 ≤ x) (hy : y ∈ Icc (6:ℝ) ρ) :
    e.M y-e.M x ≤ 20000*ρ^2*η := by
  have hx' := e.mass_mono (by norm_num : (6:ℝ) ∈ Ici (1:ℝ)) (by linarith : 1 ≤ x) hx
  have hr : 1 ≤ ρ := by linarith [hy.1,hy.2]
  have hy' := (e.mass_mono (by linarith [hy.1] : 1 ≤ y) hr hy.2).trans (e.M_le_Mg hr)
  linarith only [hm,hx',hy']

theorem difference (hρ : 60 ≤ ρ) (hη : 0 ≤ η) (ha : 1-e.A 6 ≤ 10000*η)
    (hm : e.Mg ρ - e.M 6 ≤ 20000*ρ^2*η) {x y : ℝ}
    (hx : x ∈ Icc (6:ℝ) ρ) (hy : y ∈ Icc (6:ℝ) ρ) (hxy : x ≤ y) :
    |B e y - B e x| ≤ 120000*ρ^3*η := by
  have hp : 0 < ρ := by linarith
  have hl := lower_mono e ρ hx hy hxy
  have hu := upper_mono e ρ hx hy hxy
  dsimp only at hl hu
  have hv := mul_le_mul_of_nonneg_left (mass_span hm hx.1 hy) hp.le
  have hw := mul_le_mul_of_nonneg_left (lapse_span ha hx.1 hy.1) (sq_nonneg ρ)
  have he : ρ^2*η ≤ ρ^3*η :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ ρ) (by decide)) hη
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hv,hw,he,show 0 ≤ ρ^3*η by positivity]

theorem pressure (hρ : 60 ≤ ρ) (hη : 0 ≤ η) (hA : 1/2 ≤ e.A 6)
    (ha : 1-e.A 6 ≤ 10000*η) (hm : e.Mg ρ - e.M 6 ≤ 20000*ρ^2*η)
    {d : ℝ} (hd : d ∈ Icc (6:ℝ) ρ) (hb : |B e d| ≤ 3*ρ^2*η)
    (hr : r ∈ Icc (6:ℝ) ρ) : |e.W r| ≤ 240006*ρ^3*η := by
  have he : ρ^2*η ≤ ρ^3*η :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ ρ) (by decide)) hη
  have hh : |B e r - B e d| ≤ 120000*ρ^3*η := by
    rcases le_total d r with h|h
    · exact difference hρ hη ha hm hd hr h
    rw [abs_sub_comm]
    exact difference hρ hη ha hm hr hd h
  have hc : |B e r| ≤ 120003*ρ^3*η := by
    linarith only [abs_sub_abs_le_abs_sub (B e r) (B e d),he,hh,hb]
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hf := hA.trans (e.lapse_mono (by norm_num : (6:ℝ) ∈ Ici (1:ℝ)) hr' hr.1)
  rw [B,abs_mul,abs_of_pos (e.A_pos hr')] at hc
  linarith only [hc,mul_le_mul_of_nonneg_right hf (abs_nonneg (e.W r))]

theorem stress (hρ : 60 ≤ ρ) (hm : e.Mg ρ - e.M 6 ≤ 20000*ρ^2*η) :
    (∫ r in Icc (6:ℝ) ρ, e.V r) ≤ 40000*ρ^2*η := by
  have h₆ : (1:ℝ) < 6 := by norm_num
  have hh : 6 ≤ ρ := by linarith
  obtain ⟨hi,he⟩ := e.energy_interval h₆ hh
  have hv : (∫ r in Icc (6:ℝ) ρ, e.V r) ≤ ∫ r in Icc (6:ℝ) ρ, 4*e.E r := by
    apply setIntegral_mono_on (e.residual_integrable h₆ hh) (hi.const_mul 4) measurableSet_Icc
    intro x hx
    unfold Exterior.V
    linarith only [(abs_le.mp (e.tangential (h₆.le.trans hx.1))).1]
  rw [integral_const_mul,he] at hv
  linarith only [hv,hm,e.M_le_Mg (h₆.le.trans hh)]

end Outer

theorem exterior_estimate (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hρ : 60 ≤ ρ)
    (hm : e.Mg ρ ≤ 3) (hη : 0 ≤ η) (hgap : log (e.Mg ρ) - e.score l 6 (e.Z 6) ≤ η)
    (hL : ∀ r ∈ Icc (6:ℝ) ρ, ∀ w ∈ Icc 0 (e.Z r), e.L r w ≤ 201/100)
    (hA : 1/2 ≤ e.A 6) :
    (∀ r ∈ Icc (6:ℝ) ρ, |e.M r-e.Mg ρ| + |e.A r-1| + |e.W r| ≤ outerConstant ρ*η) ∧
    (∫ r in Icc (6:ℝ) ρ, e.V r) ≤ outerConstant ρ*η := by
  have ha := Outer.lapse_loss hl hρ hm hgap hL
  obtain ⟨hg,hu⟩ := Outer.outer_gap hl hρ hm hη hgap hL
  obtain ⟨d,hd,hb⟩ := Outer.dilute_point hρ hu
  have hx := Outer.mass_loss hρ hη hA ha hg hd hb
  have he : ρ^2*η ≤ ρ^3*η :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ ρ) (by decide)) hη
  have ht : η ≤ ρ^2*η := le_mul_of_one_le_left hη (one_le_pow₀ (by linarith))
  unfold outerConstant
  refine ⟨?_,by linarith only [Outer.stress hρ hx,he,ht,hη]⟩
  intro r hr
  have hf := Outer.pressure hρ hη hA ha hx hd hb hr
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hm' := (e.mass_mono hr' (hr'.trans hr.2) hr.2).trans (e.M_le_Mg (hr'.trans hr.2))
  have hl' : (6:ℝ) ∈ Ici (1:ℝ) := by norm_num
  rw [abs_of_nonpos (sub_nonpos.mpr hm'),abs_of_nonpos (sub_nonpos.mpr (e.lapse_le_one hr'))]
  linarith only [hf,hx,he,ht,ha,hη,e.mass_mono hl' hr' hr.1,e.lapse_mono hl' hr' hr.1]

end HawkingRadiation.Stability
