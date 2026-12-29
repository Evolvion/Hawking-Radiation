import HawkingRadiation.PrecisionThermalInputs
import HawkingRadiation.FiniteEnclosures

/-! # Certified Planck moments and finite charged coefficient -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Finite

open Precision

theorem zetaFive_interval :
    zetaFive ∈ Icc 1.03692775514336992588 1.03692775514336992634 := by
  obtain ⟨hl,hu⟩ := finite_five
  obtain ⟨ha,hb⟩ := five_series
  simp only [fiveHi,fiveLo] at ha hb
  exact ⟨by linarith only [hl,ha],by linarith only [hu,hb]⟩

theorem zetaSixPrime_interval :
    zetaSixPrime ∈ Icc (-0.01285216513179572512) (-0.01285216513179481080) := by
  obtain ⟨hl,hu⟩ := finite_six
  obtain ⟨hc,hd⟩ := log_end
  obtain ⟨ha,hb⟩ := six_series
  simp only [sixHi,sixLo] at ha hb
  exact ⟨by linarith only [hu,hd,hb],by linarith only [hl,hc,ha]⟩

theorem meanA_interval : meanA ∈ Icc 0.60991826737148412 0.60991826737148413 := by
  have hp := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 5
  have hq := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 5
  rw [meanA,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by linarith only [hp,zetaFive_interval.1],by linarith only [hq,zetaFive_interval.2]⟩

theorem dZero_interval : dZero ∈ Icc 0.20610628471022704 0.20610628471022764 := by
  have hp := pow_le_pow_left₀ pi_pos.le pi_lt_d20.le 6
  have hq := pow_le_pow_left₀ (by norm_num) pi_gt_d20.le 6
  have hl : (-0.01285216513179572512)/(3.14159265358979323846^6/945) ≤
      zetaSixPrime/(π^6/945) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hq,zetaSixPrime_interval.1]
  have hu : zetaSixPrime/(π^6/945) ≤
      (-0.01285216513179481080)/(3.14159265358979323847^6/945) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hp,zetaSixPrime_interval.2]
  unfold dZero h
  exact ⟨by linarith only [hl,log_two_pi.2],by linarith only [hu,log_two_pi.1]⟩

theorem gamma_RN_interval :
    gamma 2 1 0 1 9 meanA dZero ∈ Icc 4.06580603759746 4.06580603759747 :=
  gamma_RN_enclosure dZero_interval meanA

theorem charged_interval :
    (17 + (22-4*π^2/3)*h - 24*dZero)/4 ∈ Icc 4.06580603759746 4.06580603759747 := by
  rw [← gamma_RN meanA dZero,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact gamma_RN_interval

end HawkingRadiation.Finite
