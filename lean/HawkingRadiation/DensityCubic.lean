import HawkingRadiation.DensityMass

/-! # Cubic radial factor in the positive-kernel integral -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

def cubic (x : ℝ) : ℝ := (1+x)^3
def lip (ρ : ℝ) : ℝ := 3*(1+ρ)^2

variable {x y ρ w d χ u v L F : ℝ}

theorem lip_nonneg (ρ : ℝ) : 0 ≤ lip ρ := by unfold lip; positivity
theorem cubic_nonneg (hx : 0 ≤ x) : 0 ≤ cubic x := by unfold cubic; positivity
theorem cubic_le (hx : x ∈ Icc 0 ρ) : cubic x ≤ cubic ρ :=
  pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 3

theorem cubic_weighted (hx : x ∈ Icc 0 ρ) (hy : y ∈ Icc 0 ρ)
    (hd : 0 ≤ d) (he : w*(y-x) ≤ d) :
    w*(cubic y-cubic x) ≤ lip ρ*d := by
  let c := (1+y)^2 + (1+y)*(1+x) + (1+x)^2
  have hc : 0 ≤ c := by
    have := hx.1
    have := hy.1
    unfold c
    positivity
  have hc' : c ≤ lip ρ := by
    have h₁ := pow_le_pow_left₀ (by linarith [hx.1] : 0 ≤ 1+x)
      (by linarith [hx.2] : 1+x ≤ 1+ρ) 2
    have h₂ := pow_le_pow_left₀ (by linarith [hy.1] : 0 ≤ 1+y)
      (by linarith [hy.2] : 1+y ≤ 1+ρ) 2
    unfold c lip
    linarith only [h₁,h₂,sq_nonneg (x-y)]
  have hid : w*(cubic y-cubic x) = c*(w*(y-x)) := by unfold c cubic; ring
  exact hid.trans_le ((mul_le_mul_of_nonneg_left he hc).trans
    (mul_le_mul_of_nonneg_right hc' hd))

theorem cubic_error (hx : x ∈ Icc 0 ρ) (hy : y ∈ Icc 0 ρ)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (he : w*(χ*y-x) ≤ d)
    (hχ : χ ∈ Icc (0:ℝ) 2) (hv : 0 ≤ v) :
    w*(χ*cubic y*v - cubic x*u) ≤
      cubic ρ*(w*max (χ*v-u) 0) +
      2*lip ρ*(d*v + |χ-1| *(w*y*v)) := by
  have hy' := hy.1
  have ha : w*(y-x) ≤ d + |χ-1| *(w*y) := by
    linarith only [he,mul_le_mul_of_nonneg_right (neg_le_abs (χ-1)) (mul_nonneg hw hy')]
  have h₁ : cubic x*(w*(χ*v-u)) ≤ cubic ρ*(w*max (χ*v-u) 0) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_max_left _ 0) hw) (cubic_nonneg hx.1)).trans ?_
    exact mul_le_mul_of_nonneg_right (cubic_le hx) (mul_nonneg hw (le_max_right _ _))
  have h₂ := mul_le_mul_of_nonneg_left (cubic_weighted hx hy (by positivity) ha)
    (mul_nonneg hχ.1 hv)
  have h₃ := mul_le_mul_of_nonneg_right hχ.2
    (show 0 ≤ v*(lip ρ*(d + |χ-1| *(w*y))) by have := lip_nonneg ρ; positivity)
  linarith only [h₁,h₂,h₃]

/-- The factor 2 belongs to the normalization of the inner integral. -/
theorem pointwise (hx : x ∈ Icc 0 ρ) (hy : y ∈ Icc 0 ρ)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (he : w*(χ*y-x) ≤ d)
    (hχ : χ ∈ Icc (0:ℝ) 2) (hv : 0 ≤ v) (hL : 0 ≤ L) (hf : F ∈ Icc 0 (L*w)) :
    χ*(2*F*cubic y*v) - 2*F*cubic x*u ≤
      2*L*cubic ρ*(w*max (χ*v-u) 0) +
      4*L*lip ρ*(d*v + |χ-1| *(w*y*v)) := by
  have hy' := hy.1
  have h₁ := cubic_nonneg (hx.1.trans hx.2)
  have h₂ := lip_nonneg ρ
  have h₃ : 0 ≤ max (χ*v-u) 0 := le_max_right _ _
  rcases le_total (χ*cubic y*v - cubic x*u) 0 with h | h
  · have hh : χ*(2*F*cubic y*v) - 2*F*cubic x*u ≤ 0 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hf.1 h]
    exact hh.trans (by positivity)
  have hh := mul_le_mul_of_nonneg_right hf.2 h
  linarith only [hh,mul_le_mul_of_nonneg_left (cubic_error (u := u) hx hy hw hd he hχ hv) hL]

end HawkingRadiation.Density
