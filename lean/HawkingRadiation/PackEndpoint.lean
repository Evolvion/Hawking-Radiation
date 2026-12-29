import HawkingRadiation.PackEnclose

/-! # Closing the upper-endpoint response estimate -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set MeasureTheory Real Response.Endpoint

def endpointRound (z : ℤ) := rounded (4000000000*raw z) (-28000) (-27300)

theorem endpoint_lower :
    cutoff ≤ ((↑((2:ℤ)^50):ℝ)/(2^64*scale)) ∧
    scale*((↑((2:ℤ)^50):ℝ)/(2^64*scale)) ≤ 1/16384 := by
  have hp := Response.Endpoint.scale_pos
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have he : cutoff ≤ 1/16384 := by norm_num [cutoff]
    have hi := mul_le_mul he (mul_le_mul_of_nonneg_left scale_le_one (by positivity : (0:ℝ) ≤ 2^64))
      (by positivity) (by norm_num)
    exact hi.trans (by norm_num)
  push_cast
  field_simp
  norm_num

theorem endpoint_bound (a : Full .endpoint) (hr : endpointRound a.total) :
    band ≤ -27/1000000 := by
  have ht := Response.Endpoint.scale_pos
  have hb : Total spectral scale perResponse flatResponse (2^50) (Bin.topIndex 1 42)
      (raw a.total) := a.certified
  have hk : (1:ℚ) ∈ Icc (0.056:ℚ) 1 := by norm_num
  have hK : 42 ∈ Set.Icc (32:ℕ) 42 := by decide
  have hj := Bin.topIndex_bound hk hK scale_eq
  have hh : 42 ≤ (Bin.topIndex 1 42:ℝ)/(2^64*scale) := by
    simpa only [Nat.cast_ofNat] using sub_nonneg.mp hj.1
  have he := hb.bound ht (Bin.topIndex_high hk hK scale_eq)
    (by norm_num [perResponse]) (by norm_num [flatResponse])
  refine band_of_interval endpoint_lower.1 endpoint_lower.2 hh ?_
  rw [intervalIntegral.integral_of_le (div_le_div_of_nonneg_right
    (by exact_mod_cast hb.lt.le) (by positivity))]
  have hv := (rounded_ok hr).2
  push_cast at hv
  have hnum : 1000000000*((raw a.total:ℝ)/scale) =
      4000000000*(raw a.total:ℝ)*π := by
    rw [scale_eq,Rat.cast_one,div_div_eq_mul_div]
    ring
  have hv' : 1000000000*((raw a.total:ℝ)/scale) ≤ -27300 := by rw [hnum]; exact hv
  unfold perResponse flatResponse at he
  linarith only [hv',(abs_le.mp he).2]

end HawkingRadiation.Pack
