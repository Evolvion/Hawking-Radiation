import HawkingRadiation.PackEnclose

/-! # Closing the four finite comparisons from exact interval sums -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set MeasureTheory Real WaveCert FiniteLayer HawkingRadiation.Uniform

namespace Sample

def window : Sample → ThermalWindow
  | .hot => NearHorizon.waveWindow
  | _ => coldWindow

theorem difference (s : Sample) :
    |s.window.difference s.model - (s.partialPower false - s.partialPower true)| ≤ 1/10^10 := by
  have he := s.upper_bounds
  cases s
  · exact hot_window he
  · exact outer_window (L := 0.002) (τ := 0.056) (by norm_num) (by norm_num) he
  · exact outer_window (L := 0.0001) (τ := 0.05675) (by norm_num) (by norm_num) he
  exact outer_window (L := 0.0001) (τ := 0.0568) (by norm_num) (by norm_num) he

def scaled (s : Sample) (z : ℤ) := 40000000000 * raw z / s.temperature

theorem scaled_eq (s : Sample) (z w : ℤ) :
    (s.scaled (z-w):ℝ)*π =
    10000000000*((raw z:ℝ)/horizonScale s.model - (raw w:ℝ)/horizonScale s.model) := by
  rw [scaled,raw_sub,s.scale,div_div_eq_mul_div,div_div_eq_mul_div]
  push_cast
  ring

theorem comparison (s : Sample) (a : Full (.power s false)) (b : Full (.power s true)) :
    |10000000000*s.window.difference s.model - (s.scaled (a.total-b.total):ℝ)*π| < 12 := by
  rw [s.scaled_eq]
  have ha := abs_le.mp (s.estimate false a)
  have hb := abs_le.mp (s.estimate true b)
  have hd := abs_le.mp s.difference
  unfold perPower flatPower at ha hb
  rw [abs_lt]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hd.1,hd.2]

theorem finish (s : Sample) (a : Full (.power s false)) (b : Full (.power s true))
    (l u : ℤ) (h : rounded (s.scaled (a.total-b.total)) (l+12) (u-12)) :
    10000000000*s.window.difference s.model ∈ Ioo (l:ℝ) (u:ℝ) := by
  have hr := rounded_ok h
  push_cast at hr
  have hc := abs_lt.mp (s.comparison a b)
  exact ⟨by linarith only [hr.1,hc.1],by linarith only [hr.2,hc.2]⟩

end Sample

end HawkingRadiation.Pack
