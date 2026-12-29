import HawkingRadiation.ReferenceWaveOuterWall
import HawkingRadiation.FarCompare

/-! # The common Schwarzschild wall through second order

Compare two masses at the same reflecting radius. The forced-flux
estimate bounds the difference of the radial energy weights by a
multiple of |m-n|/r. Integration to 1/a² costs only a logarithm. Beyond
that point the separate tail bounds are already quadratic in the cut.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

variable {a k m n r : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}
  {v : Wave (schwarzschild n) k (Ioi n)}

namespace Cut

variable (h : Cut w a) (g : Cut v a)
include h g

theorem solution_distance (hr : a ≤ r) :
    |w.u r-v.u r| ≤ 16*k^2*r*|m-n| := by
  have hh (x : ℝ) (hx : x ∈ Icc a r) :
      |x*(schwarzschild m x-schwarzschild n x)| ≤ |m-n| := by
    have hp := h.pos.trans_le hx.1
    rw [show x*(schwarzschild m x-schwarzschild n x) = n-m by
      unfold schwarzschild; field_simp; ring,abs_sub_comm]
  have hu := Far.difference h.wall g.wall (Schwarzschild.speed h.mass)
    (Schwarzschild.speed g.mass) h.positive h.inside g.inside hr (by norm_num : (0:ℝ) < 1/2)
    (abs_nonneg _) (fun _ hx => ⟨h.floor hx.1,g.floor hx.1⟩) hh
  exact hu.1.trans_eq (by unfold Far.driveBound; ring)

theorem weight_distance (hr : a ≤ r) :
    |Schwarzschild.weight w r-Schwarzschild.weight v r| ≤ 104*k^2*|m-n|/r := by
  have hp := h.pos.trans_le hr
  have hu := (h.wall.component_bounds (Schwarzschild.speed h.mass) h.inside hr).1
  have hv := (g.wall.component_bounds (Schwarzschild.speed g.mass) g.inside hr).1
  have hd : |w.u r^2 - v.u r^2| ≤ 2*(16*k^2*r*|m-n|) := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le ..).trans (by linarith)) (h.solution_distance g hr)
      (abs_nonneg _) (by norm_num)
  have he : |1-v.u r^2| ≤ 2*(k^2*r^2) := by
    rw [← one_pow 2,sq_sub_sq,abs_mul,abs_sub_comm 1]
    exact mul_le_mul ((abs_add_le ..).trans (by rw [abs_one]; linarith)) (g.field hr)
      (abs_nonneg _) (by norm_num)
  have h₀ : |3-4*m/r| ≤ 3 := by
    have hm := h.mass
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
      linarith [h.gap]
    exact sub_le_self _ (by positivity)
  have h₁ := mul_le_mul h₀ hd (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*|m-n|/r)
  have hi : Schwarzschild.weight w r-Schwarzschild.weight v r =
      (-(3-4*m/r)*(w.u r^2-v.u r^2) - 4*(m-n)/r*(1-v.u r^2))/r^2 := by
    unfold Schwarzschild.weight
    ring
  rw [hi,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans ?_
  rw [abs_mul,abs_neg,abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg r)).trans_eq (by
    field_simp
    ring)

omit g in
theorem weight_int :
    IntegrableOn (Schwarzschild.weight w) (Ioi a) :=
  Schwarzschild.weight_integrable h.wall h.mass h.inside (by linarith [h.mass,h.gap])
    h.positive

omit g in
theorem tail (hr : a ≤ r) :
    |∫ x in Ioi r, Schwarzschild.weight w x| ≤ 3/r := by
  have hp := h.pos.trans_le hr
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hp).const_mul (3:ℝ)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu := hp.trans hx
    have hx' := hr.trans (le_of_lt hx)
    rw [Real.norm_eq_abs,abs_of_nonneg (Schwarzschild.weight_nonneg w h.wall h.mass
      h.inside (by linarith [h.mass,h.gap]) hx'),rpow_neg hu.le,Real.rpow_two,← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact Schwarzschild.weight_top h.wall h.mass h.inside hx'
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hp]
  norm_num [rpow_neg hp.le,div_eq_mul_inv]

theorem near_difference (hr : a ≤ r) :
    |∫ x in a..r, Schwarzschild.weight w x-Schwarzschild.weight v x| ≤
      104*k^2*|m-n| *log (r/a) := by
  have hp := h.pos
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    ((h.weight_int.sub g.weight_int).mono_set Ioc_subset_Ioi_self)
  have hc : IntervalIntegrable (fun x => 104*k^2*|m-n| *x⁻¹) volume a r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hr
    intro x hx
    have hu := hp.trans_le hx.1
    fun_prop (disch := positivity)
  have hu : 0 ∉ uIcc a r := by rw [uIcc_of_le hr]; exact fun hx => hp.not_ge hx.1
  rw [← integral_inv hu,← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hr).trans
    (intervalIntegral.integral_mono_on hr hi.norm hc ?_)
  intro x hx
  rw [Real.norm_eq_abs,← div_eq_mul_inv]
  exact h.weight_distance g hx.1

theorem cost_difference (ha : a ≤ 1) :
    |Schwarzschild.costIntegral w a-Schwarzschild.costIntegral v a| ≤
      312*k^2*|m-n| *log (1/a)+6*a^2 := by
  have hp := h.pos
  have hu : a ≤ 1/a^2 := ha.trans (one_le_div (by positivity) |>.mpr
    (by simpa using pow_le_pow_left₀ hp.le ha 2))
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
    (h.weight_int.mono_set Ioc_subset_Ioi_self)
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
    (g.weight_int.mono_set Ioc_subset_Ioi_self)
  have hh := h.near_difference g hu
  rw [intervalIntegral.integral_sub hi hj,← intervalIntegral.integral_Ioi_sub_Ioi h.weight_int hu,
    ← intervalIntegral.integral_Ioi_sub_Ioi g.weight_int hu,sub_sub_sub_comm] at hh
  have he : log (1/a^2/a) = 3*log (1/a) := by
    rw [show 1/a^2/a = (1/a)^3 by ring,log_pow]
    norm_num
  rw [he] at hh
  unfold Schwarzschild.costIntegral
  have hk := (abs_sub _ _).trans (add_le_add (h.tail hu) (g.tail hu))
  rw [show 3/(1/a^2) = 3*a^2 by field_simp] at hk
  have hd := (abs_sub_abs_le_abs_sub _ _).trans hh
  linarith only [hd,hk]

end Cut
end HawkingRadiation.ReferenceWave.Outer
