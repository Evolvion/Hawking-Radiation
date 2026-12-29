import HawkingRadiation.FiniteLayerFamily
import HawkingRadiation.HotTail

/-! # Transfer compact-band enclosures to spherical luminosities -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace HawkingRadiation.FiniteLayer

def coldWindow : ThermalWindow :=
  ⟨36*(2/3)^86,36,0.056,by positivity,by norm_num,by norm_num⟩

theorem cold_limit : coldWindow.limit < 1 / 10000000000 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 36
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_one] at he
  have h₁ : 60/(π^2*0.056^2) ≤ 2200 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) pi_gt_three.le 2]
  have h₂ : (36+1)/(exp 36 - 1) ≤ (36+1)/(2.7^36 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (sub_le_sub_right he 1)
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 36))
  change 60/(π^2*0.056^2)*(36*(2/3)^86+(36+1)/(exp 36-1)) < _
  exact lt_of_le_of_lt (mul_le_mul h₁ (add_le_add_right h₂ (36*(2/3)^86))
    (add_nonneg (by positivity) (div_nonneg (by norm_num) hp.le)) (by norm_num)) (by norm_num)

/-- A single tail allowance suffices, as each omitted power is nonnegative. -/
theorem transfer_enclosure (w : ThermalWindow) {e : Exterior} (ht : w.temp ≤ e.τ)
    {c l u : ℝ} (hc : w.limit < c/10000000000)
    (h : 10000000000*w.difference e ∈ Ioo (10*l+c) (10*u-c)) :
    1000000000*(sphericalPower e-Charged.power e.τ) ∈ Ioo l u := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (w.error ht)
  constructor <;> linarith only [h.1,h.2,h₁,h₂,hc]

def hotBand : ℝ := 10000000000 * NearHorizon.waveWindow.difference inside

def outerBand (L τ : ℝ) : ℝ := 10000000000 * coldWindow.difference (outerModel L τ)

theorem hot_comparison (h : hotBand ∈ Ioo (-12614:ℝ) (-12586)) :
    1000000000*(sphericalPower inside-Charged.power (9/10)) ∈ Ioo (-1262:ℝ) (-1258) := by
  have ht := inside_physical.2.2
  rw [← ht]
  apply transfer_enclosure NearHorizon.waveWindow (by rw [ht]; exact le_rfl)
    NearHorizon.tailMajorant_lt
  norm_num
  exact h

theorem outer_comparison {L τ l u : ℝ} (hl : L ∈ Icc (0:ℝ) 0.002)
    (ht : τ ∈ Icc (0.056:ℝ) 0.0568)
    (h : outerBand L τ ∈ Ioo (10*l+1) (10*u-1)) :
    1000000000*(sphericalPower (outerModel L τ)-Charged.power τ) ∈ Ioo l u := by
  have he := (outer_physical hl ht).2.2
  have hi : coldWindow.temp ≤ (outerModel L τ).τ := by rw [he]; exact ht.1
  have hg := transfer_enclosure coldWindow hi cold_limit h
  rw [he] at hg
  exact hg

end HawkingRadiation.FiniteLayer
