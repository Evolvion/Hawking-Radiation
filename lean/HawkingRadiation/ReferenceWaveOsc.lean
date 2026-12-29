import HawkingRadiation.Finite

/-! # A shared oscillatory integral for the two radial ends -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Osc

def Z (L : ℝ → ℝ) (c v : ℝ) :=
  2*L v*(∫ u in (0:ℝ)..v, L u*(cos (c*v)-cos (c*(v+u))))

def A (L : ℝ → ℝ) (c v : ℝ) := ∫ u in (0:ℝ)..v, L u*sin (c*u)/2

def B (L : ℝ → ℝ) (c v : ℝ) := ∫ u in (0:ℝ)..v, L u*(1-cos (c*u))/2

structure Kernel (L : ℝ → ℝ) : Prop where
  bound : ∀ x, 0 < x → L x ∈ Icc 0 (1/x)
  diff : ∀ x, 0 < x → ∃ d, HasDerivAt L d x ∧ |d| ≤ 1/x^2

theorem invKernel : Kernel (fun x => 1/x) where
  bound _ hx := ⟨by positivity,le_rfl⟩
  diff x hx := by
    refine ⟨_,(hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx.ne',?_⟩
    simp [abs_div]

variable {L : ℝ → ℝ} {c v : ℝ}

namespace Kernel
variable (h : Kernel L)
include h

theorem cont {x : ℝ} (hx : 0 < x) : ContinuousAt L x :=
  (h.diff x hx).choose_spec.1.continuousAt

theorem multiply {x : ℝ} (hx : 0 < x) {u C : ℝ} (hu : |u| ≤ C*x) : |L x*u| ≤ C := by
  have hh := h.bound x hx
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu) hx
  rw [abs_mul,abs_of_nonneg hh.1]
  exact (mul_le_mul hh.2 hu (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem bounded_integrable {f : ℝ → ℝ} {K : ℝ} (hv : 0 ≤ v)
    (hc : ContinuousOn f (Ioi 0)) (hb : ∀ x, 0 < x → |f x| ≤ K*x) :
    IntervalIntegrable (fun x => L x*f x) volume 0 v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv]
  have hu : ContinuousOn (fun x => L x*f x) (Ioc 0 v) :=
    (show ContinuousOn L (Ioc 0 v) from
      fun _ hx => (h.cont hx.1).continuousWithinAt).mul (hc.mono Ioc_subset_Ioi_self)
  refine Integrable.mono' (integrableOn_const (C := K)
    (by rw [Real.volume_Ioc]; finiteness)) (hu.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact h.multiply hx.1 (hb x hx.1)

theorem intA (hv : 0 ≤ v) (c : ℝ) :
    IntervalIntegrable (fun x => L x*sin (c*x)/2) volume 0 v := by
  apply IntervalIntegrable.div_const
  exact h.bounded_integrable (K := |c|) hv (by fun_prop)
    (fun x hx => abs_sin_le_abs.trans_eq (by rw [abs_mul,abs_of_pos hx]))

theorem intB (hv : 0 ≤ v) (c : ℝ) :
    IntervalIntegrable (fun x => L x*(1-cos (c*x))/2) volume 0 v := by
  apply IntervalIntegrable.div_const
  apply h.bounded_integrable (K := |c|) hv (by fun_prop)
  intro x hx
  simpa only [cos_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hx] using abs_cos_sub_cos_le 0 (c*x)

theorem dA (hv : 0 < v) (c : ℝ) :
    HasDerivAt (A L c) (L v*sin (c*v)/2) v := by
  have hc : ContinuousOn (fun x => L x*sin (c*x)/2) (Ioi 0) :=
    ((show ContinuousOn L (Ioi 0) from fun _ hx => (h.cont hx).continuousWithinAt).mul
      (by fun_prop)).div_const _
  exact intervalIntegral.integral_hasDerivAt_right (h.intA hv.le c)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hc.continuousAt (isOpen_Ioi.mem_nhds hv))

theorem dB (hv : 0 < v) (c : ℝ) :
    HasDerivAt (B L c) (L v*(1-cos (c*v))/2) v := by
  have hc : ContinuousOn (fun x => L x*(1-cos (c*x))/2) (Ioi 0) :=
    ((show ContinuousOn L (Ioi 0) from fun _ hx => (h.cont hx).continuousWithinAt).mul
      (by fun_prop)).div_const _
  exact intervalIntegral.integral_hasDerivAt_right (h.intB hv.le c)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hc.continuousAt (isOpen_Ioi.mem_nhds hv))

theorem Z_eq (hv : 0 ≤ v) (c : ℝ) : Z L c v =
    4*L v*(cos (c*v)*B L c v+sin (c*v)*A L c v) := by
  unfold Z B A
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((h.intB hv c).const_mul _) ((h.intA hv c).const_mul _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [mul_add c v u,cos_add]
  ring

end Kernel
end HawkingRadiation.ReferenceWave.Osc
