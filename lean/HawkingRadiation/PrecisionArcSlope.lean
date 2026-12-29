import HawkingRadiation.PrecisionArcExponential

/-! # Uniform error in the slope of the optical coordinate -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

variable {c : ℝ}

theorem close_prod {a b x y u v s t : ℝ}
    (h₁ : |a-x| ≤ u) (h₂ : |b-y| ≤ v) (ha : |a| ≤ s) (hy : |y| ≤ t) :
    |a*b-x*y| ≤ s*v+u*t := by
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  exact (abs_add_le _ _).trans (add_le_add (prod_bound ha h₂) (prod_bound h₁ hy))

def weightedSlope (c : ℝ) :=
  Layer.Xc lStar c+x c*(Support.N (x c) c / Support.D (x c) c)

def polySlope (c : ℝ) := 8*root.diff.atC c+root.atC c*(8*nl.diff.atC c)

theorem x_abs (hc : c ∈ segment) : |x c| ≤ 3 := by
  rw [abs_of_pos (xp hc)]
  exact (x_mem hc).2.le

theorem root_abs (hc : c ∈ segment) : |root.atC c| ≤ 3 := by
  rw [abs_le]
  constructor <;> linarith [(root_mem hc).1,(root_mem hc).2]

theorem slope_near (hc : c ∈ segment) :
    |weightedSlope c-polySlope c| ≤ 7/10^16 := by
  have hh := close_prod (root_close meanA_interval hc) (n_close meanA_interval hc)
    (x_abs hc) (nl_bound hc)
  unfold weightedSlope polySlope
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (xc_close' hc) hh).trans (by norm_num))

theorem polySlope_bound (hc : c ∈ segment) : |polySlope c| ≤ 3.6 :=
  (abs_add_le _ _).trans ((add_le_add (root_diff_bound hc)
    (prod_bound (root_abs hc) (nl_bound hc))).trans (by norm_num))

theorem den_near (hc : c ∈ segment) :
    |(x c*x c-x c+c)-(root.atC c*root.atC c-root.atC c+c)| ≤ 5/10^16 := by
  have hi : |x c+root.atC c-1| ≤ 5 := by
    rw [abs_le]
    constructor <;> linarith [(x_mem hc).1,(x_mem hc).2,(root_mem hc).1,(root_mem hc).2]
  rw [show x c*x c-x c+c-(root.atC c*root.atC c-root.atC c+c) =
    (x c-root.atC c)*(x c+root.atC c-1) by ring]
  exact (prod_bound (root_close meanA_interval hc) hi).trans (by norm_num)

theorem den_pos (hc : c ∈ segment) : 2.9 ≤ x c*x c-x c+c := by
  nlinarith only [(x_mem hc).1,hc.1]

theorem slope_product (hc : c ∈ segment) :
    |weightedSlope c * exp (Z c) - polySlope c * red.atC c| ≤ 2/10^15 := by
  have he : |exp (Z c)| ≤ 1.1 := by
    rw [abs_of_pos (exp_pos _)]
    linarith only [(abs_le.mp (red_close hc)).2,(red_range hc).2]
  rw [mul_comm (weightedSlope _),mul_comm (polySlope _)]
  exact (close_prod (red_close hc) (slope_near hc) he
    (polySlope_bound hc)).trans (by norm_num)

theorem dz_identity (hc : c ∈ segment) :
    dz c * (x c*x c-x c+c) = -(weightedSlope c * exp (Z c)) := by
  have hx := xp hc
  have hd : 0 < x c*x c-x c+c := by linarith only [den_pos hc]
  rw [dz,show x c-1+c/x c = (x c*x c-x c+c)/x c by field_simp,
    div_div_eq_mul_div,div_mul_cancel₀ _ hd.ne',weightedSlope,Layer.rate]
  change -(Layer.Xc lStar c / x c + Support.N (x c) c / Support.D (x c) c) *
    exp (Z c) * x c = _
  rw [show -(Layer.Xc lStar c / x c + Support.N (x c) c / Support.D (x c) c) *
    exp (Z c) * x c = -((Layer.Xc lStar c / x c * x c +
      x c * (Support.N (x c) c / Support.D (x c) c)) * exp (Z c)) by ring,
    div_mul_cancel₀ _ hx.ne']

theorem dz_close (hc : c ∈ segment) : |dz c - 8*optical.diff.atC c| ≤ 1/10^15 := by
  have hd := den_pos hc
  have hp : 0 < x c*x c-x c+c := by linarith only [hd]
  rw [← mul_le_mul_iff_left₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    sub_mul,dz_identity hc,abs_le]
  have h₁ := abs_le.mp (slope_product hc)
  have h₂ := abs_le.mp (prod_bound (optical_drange hc) (den_near hc))
  have h₃ := abs_le.mp (optical_res hc)
  unfold polySlope at h₁
  constructor <;> linarith only [hd,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end HawkingRadiation.Precision.Harmonic
