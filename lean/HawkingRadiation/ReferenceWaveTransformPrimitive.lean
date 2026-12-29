import HawkingRadiation.ReferenceWaveTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The real rotation and the complex Riccati primitive -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Osc
open HawkingRadiation.Finite HawkingRadiation.Uniform

variable {a v : ℝ}

theorem unitKernel : Kernel unit where
  bound x hx := ⟨one_div_nonneg.mpr (by linarith [add_one_le_exp x]),
    one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])⟩
  diff x hx := by
    have hp := sub_pos.mpr (one_lt_exp_iff.mpr hx)
    refine ⟨_,(hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_exp x).sub_const 1)
      hp.ne',?_⟩
    rw [zero_mul,one_mul,zero_sub,abs_div,abs_neg,abs_of_pos (exp_pos _),
      abs_of_pos (sq_pos_of_pos hp),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hs : x/2 < sinh (x/2) := Real.self_lt_sinh_iff.mpr (half_pos hx)
    rw [sinh_eq,exp_neg,lt_div_iff₀ (by norm_num : (0:ℝ) < 2),lt_sub_comm,inv_lt_iff_one_lt_mul₀
      (exp_pos _)] at hs
    have he : exp x = exp (x/2)^2 := by rw [← exp_nat_mul]; norm_num; ring
    rw [he]
    have hu : x*exp (x/2) ≤ exp (x/2)^2-1 := by linarith
    exact (by ring : exp (x/2)^2*x^2 = (x*exp (x/2))^2).trans_le
      (pow_le_pow_left₀ (by positivity) hu 2)

theorem tail_mass (hv : 0 < v) :
    IntegrableOn unit (Ioi v) ∧ (∫ x in Ioi v, unit x) = logPlanck v := by
  let F (x : ℝ) := log (1-exp (-x))
  have hd (x : ℝ) (hx : x ∈ Ici v) : HasDerivAt F (unit x) x := by
    have hp := hv.trans_le hx
    have hu := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
    apply ((((hasDerivAt_id' x).neg.exp).const_sub 1).log hu.ne').congr_deriv
    have he := sub_pos.mpr (one_lt_exp_iff.mpr hp)
    dsimp only [Pi.neg_apply]
    rw [exp_neg,unit]
    field_simp
  have hp (x : ℝ) (hx : x ∈ Ioi v) := (unitKernel.bound _ (hv.trans hx)).1
  have hh : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_exp_neg_atTop_nhds_zero.const_sub 1).log (by norm_num)
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hh,by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hh,zero_sub]; rfl⟩

theorem wave_cont (a : ℝ) : Continuous (wave a) := by unfold wave; fun_prop

theorem tail_bound (a : ℝ) (hv : 0 < v) : ‖tail a v‖ ≤ logPlanck v := by
  rw [← (tail_mass hv).2]
  apply norm_integral_le_of_norm_le (tail_mass hv).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (unitKernel.bound _ (hv.trans hu)).1,
    wave_abs,mul_one]

theorem dtail (a : ℝ) (hv : 0 < v) :
    HasDerivAt (tail a) (-((unit v:ℂ)*wave a v)) v := by
  let f (u : ℝ) := (unit u:ℂ)*wave a u
  have hc : ContinuousOn f (Ioi 0) :=
    fun x hx => ((Complex.continuous_ofReal.continuousAt.comp (unitKernel.cont hx)).mul (wave_cont a).continuousAt).continuousWithinAt
  have hh := half_pos hv
  have hi : IntegrableOn f (Ioi (v/2)) := by
    apply Integrable.mono' (tail_mass hh).1
      ((hc.mono (Ioi_subset_Ioi hh.le)).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [show f u = _ from rfl,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (unitKernel.bound _ (hh.trans hu)).1,wave_abs,mul_one]
  have hu := (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_lt_self hv).le).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have he := intervalIntegral.integral_hasDerivAt_right hu
    (hc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hc.continuousAt (isOpen_Ioi.mem_nhds hv))
  apply (he.const_sub (tail a (v/2))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (half_lt_self hv)] with u hu'
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hu'.le]
  unfold tail f
  rw [sub_sub_cancel]

theorem front_bound (a : ℝ) (hv : 0 < v) :
    IntervalIntegrable (fun u => (unit u:ℂ)*(1-wave a u)) volume 0 v ∧
    ‖front a v‖ ≤ |a| *v := by
  let f (u : ℝ) := (unit u:ℂ)*(1-wave a u)
  have hc : ContinuousOn f (Ioi 0) :=
    fun x hx => ((Complex.continuous_ofReal.continuousAt.comp (unitKernel.cont hx)).mul
      (continuousAt_const.sub (wave_cont a).continuousAt)).continuousWithinAt
  have he (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ |a| := by
    unfold f
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (unitKernel.bound _ hu).1]
    exact (mul_le_mul (unitKernel.bound _ hu).2 (wave_shift a hu) (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv.le]
    exact Integrable.mono' (integrableOn_const (C := |a|) (by rw [Real.volume_Ioc]; finiteness))
      ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu => he _ hu.1)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |a|) ?_).trans_eq
  · rw [sub_zero,abs_of_pos hv]
  rw [uIoc_of_le hv.le]
  exact fun _ hu => he _ hu.1

theorem dfront (a : ℝ) (hv : 0 < v) :
    HasDerivAt (front a) ((unit v:ℂ)*(1-wave a v)) v := by
  have hc : ContinuousOn (fun u => (unit u:ℂ)*(1-wave a u)) (Ioi 0) :=
    fun _ hx => ((Complex.continuous_ofReal.continuousAt.comp (unitKernel.cont hx)).mul
      (continuousAt_const.sub (wave_cont a).continuousAt)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (front_bound a hv).1
    (hc.stronglyMeasurableAtFilter isOpen_Ioi v hv) (hc.continuousAt (isOpen_Ioi.mem_nhds hv))

def primitive (a v : ℝ) :=
  (1-wave (-a) v)*tail a v^2 - 2*tail a v*front a v

theorem wave_opposite (a v : ℝ) : wave (-a) v*wave a v = 1 := by
  rw [wave_eq,wave_eq,← Complex.exp_add,neg_mul,Complex.ofReal_neg]
  simp

theorem dprimitive (a : ℝ) (hv : 0 < v) :
    HasDerivAt (primitive a)
      (2*(unit v:ℂ)*wave a v*front a v -
        pole a*wave a v*(linearProfile (pole a) v)^2) v := by
  have hd : HasDerivAt (wave (-a)) (wave (-a) v*pole a) v := by
    apply (((hasDerivAt_id' v).ofReal_comp.const_mul (-pole (-a))).cexp).congr_deriv
    simp [wave,pole]
  have hu := dtail a hv
  apply (((hd.const_sub 1).fun_mul (hu.fun_pow 2)).fun_sub
    ((hu.const_mul 2).fun_mul (dfront a hv))).congr_deriv
  rw [tail_series a hv]
  norm_num
  linear_combination (-pole a*wave a v*(linearProfile (pole a) v)^2 +
    2*(unit v:ℂ)*wave a v*linearProfile (pole a) v)*(wave_opposite a v)

end HawkingRadiation.ReferenceWave.Osc
