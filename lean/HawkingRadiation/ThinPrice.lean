import HawkingRadiation.ThinCurve
import HawkingRadiation.PrecisionThermal
import HawkingRadiation.Thermodynamics

/-! # Certified separation of the five-radius slope -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Thin

def coefficient := cost Support.seriesMoment mass alpha / (4*π)

theorem jump : (1-alpha)*(80*alpha-25)=alpha := by
  unfold alpha
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]

theorem alpha_interval : alpha ∈ Icc 0.981662479035539984 0.981662479035539986 := by
  have hl : 3.31662479035539984 < √11 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : √11 < 3.31662479035539985 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold alpha
  constructor <;> linarith

theorem mass_interval : mass ∈ Icc 1.91628408721215365 1.91628408721215368 := by
  obtain ⟨hl,hu⟩ := alpha_interval
  unfold mass
  have ha := alpha_pos
  constructor
  · exact le_trans (by norm_num : (1.91628408721215365:ℝ) ≤ 5-16/5*0.981662479035539986^2)
      (by gcongr)
  · exact le_trans (by gcongr) (by norm_num :
      (5:ℝ)-16/5*0.981662479035539984^2 ≤ 1.91628408721215368)

theorem price : coefficient = Finite.sigma mass alpha Finite.meanA := by
  rw [Finite.meanA,show Finite.zetaFive = Support.zetaFive by rfl,← slope_eq_sigma,slope_eq_cost]
  rfl

theorem coefficient_interval : coefficient ∈ Icc 2.940042401649740 2.940042401649742 := by
  have hp := pi_pos
  have h₀ := alpha_pos
  have h₁ := mass_pos
  obtain ⟨hal,hau⟩ := alpha_interval
  obtain ⟨hml,hmu⟩ := mass_interval
  obtain ⟨hl,hu⟩ := Finite.meanA_interval
  have hπl := pi_gt_d20.le
  have hπu := pi_lt_d20.le
  have hm : 0 < Finite.meanA := by linarith only [hl]
  have hc : 0 < 3-π*Finite.meanA := by
    have hh := mul_le_mul hπu hu hm.le (by norm_num)
    linarith only [hh]
  rw [price,Finite.sigma,mem_Icc]
  constructor
  · calc
      _ ≤ (3.14159265358979323846:ℝ)*0.60991826737148412*1.91628408721215365/2+
          (3-3.14159265358979323847*0.60991826737148413)/0.981662479035539986 :=
        by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (3.14159265358979323847:ℝ)*0.60991826737148413*1.91628408721215368/2+
          (3-3.14159265358979323846*0.60991826737148412)/0.981662479035539984 :=
        by gcongr
      _ ≤ _ := by norm_num

end HawkingRadiation.Thin
