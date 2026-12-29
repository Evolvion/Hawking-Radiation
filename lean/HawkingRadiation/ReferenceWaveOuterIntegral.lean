import HawkingRadiation.ReferenceWaveOuterDensity

/-! # Integrated exterior wall logarithm, with uniform remainder

The bound depends only on the frequency polynomial and the cut,
with no rate assumption on the convergence of mass. It applies to
moving comparison walls as well as the reference exterior.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

variable {a k m : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}
  {P : Solution (schwarzschild m) k (Ioi m)}

private theorem integral_rem (hk : 0 < k) (ha : 0 < a) (ha' : a ≤ 1) :
    IntervalIntegrable (rem k a) volume a 1 ∧
    (∫ x in a..1, rem k a x) ≤ a*(85*k^2+bounded k) := by
  let F (x : ℝ) := -k^2*a^2*(85+60*(log x-log a))/x + a*bounded k*x
  have hd (x : ℝ) (hx : x ∈ uIcc a 1) : HasDerivAt F (rem k a x) x := by
    rw [uIcc_of_le ha'] at hx
    have hp := ha.trans_le hx.1
    have hu := ((((hasDerivAt_log hp.ne').sub_const (log a)).const_mul 60).const_add 85).const_mul
      (-k^2*a^2)
    apply ((hu.fun_div (hasDerivAt_id' x) hp.ne').fun_add
      ((hasDerivAt_id' x).const_mul (a*bounded k))).congr_deriv
    rw [rem,log_div hp.ne' ha.ne']
    field_simp
    ring
  have hc : ContinuousOn (rem k a) (Icc a 1) := by
    intro x hx
    have hp := ha.trans_le hx.1
    unfold rem
    fun_prop (disch := positivity)
  have hi := hc.intervalIntegrable_of_Icc ha' (μ := volume)
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hb : 0 ≤ bounded k := by unfold bounded force; positivity
  have hl := log_nonpos ha.le ha'
  have he : F a = -85*k^2*a + a^2*bounded k := by unfold F; field_simp; ring
  rw [he]
  unfold F
  rw [log_one,div_one]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k^2*a^2 by positivity) hl,
    show 0 ≤ k^2*a^2 by positivity, show 0 ≤ a^2*bounded k by positivity]

private theorem initial (hk : 0 < k) (ha : 0 < a) :
    |(∫ r in Ioi 0, flat k r) - ∫ r in Ioi a, flat k r| ≤ 6*k^2*a := by
  rw [intervalIntegral.integral_Ioi_sub_Ioi (flat_integrable hk) ha.le,
    intervalIntegral.integral_of_le ha.le,← Real.norm_eq_abs]
  have hh := norm_setIntegral_le_of_norm_le_const
    (show volume (Ioc 0 a) < ⊤ by rw [Real.volume_Ioc]; finiteness)
    (f := flat k) (C := 6*k^2) (fun _ hx => by
      rw [Real.norm_eq_abs]
      exact flat_bound hk hx.1)
  rwa [Real.volume_real_Ioc,sub_zero,max_eq_left ha.le] at hh

def error (k : ℝ) := 91*k^2+bounded k + 144*k+16

namespace Cut

variable (h : Cut w a)
include h

theorem integrable :
    IntegrableOn (fun r => Schwarzschild.weight w r-flat k r) (Ioi a) :=
  (Schwarzschild.weight_integrable h.wall h.mass h.inside (by linarith [h.mass,h.gap])
    h.positive).sub ((flat_integrable h.positive).mono_set (Ioi_subset_Ioi h.pos.le))

theorem far_integral (ha : a ≤ 1) :
    |∫ r in Ioi (1:ℝ), Schwarzschild.weight w r-flat k r| ≤ a*(144*k+16) := by
  have hk := h.positive
  have hx := h.pos
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul (a*(144*k+16))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx'
    have hp : (1:ℝ) ≤ x := le_of_lt hx'
    rw [Real.norm_eq_abs, Real.rpow_neg (zero_le_one.trans hp),
      Real.rpow_two, ← div_eq_mul_inv]
    exact h.far ha hp
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num

theorem near_integral (ha : a ≤ 1) :
    |(∫ r in a..1, Schwarzschild.weight w r-flat k r) - drift k m*log (1/a)| ≤
      a*(85*k^2+bounded k) := by
  have hp := h.pos
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
    (h.integrable.mono_set Ioc_subset_Ioi_self)
  have hr := integral_rem h.positive hp ha
  have hd : IntervalIntegrable (fun x => drift k m*x⁻¹) volume a 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    intro x hx
    have hx' := hp.trans_le hx.1
    fun_prop (disch := positivity)
  have hu : 0 ∉ uIcc a 1 := by rw [uIcc_of_le ha]; exact fun hx => hp.not_ge hx.1
  rw [← integral_inv hu,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi hd,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans
    ((intervalIntegral.integral_mono_on ha (hi.sub hd).norm hr.1 ?_).trans hr.2)
  intro x hx
  rw [Real.norm_eq_abs,← div_eq_mul_inv]
  exact h.near hx.1 hx.2

theorem cost_integral (ha : a ≤ 1) :
    |Schwarzschild.costIntegral w a-π*k-drift k m*log (1/a)| ≤ a*error k := by
  have h₀ := initial h.positive h.pos
  have h₁ := h.near_integral ha
  have h₂ := h.far_integral ha
  have hi := Schwarzschild.weight_integrable h.wall h.mass h.inside
    (by linarith [h.mass,h.gap]) h.positive
  have hf := (flat_integrable h.positive).mono_set (Ioi_subset_Ioi h.pos.le)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi h.integrable ha,integral_sub hi hf] at h₁
  rw [show (∫ r in Ioi 0, flat k r) = π*k from Schwarzschild.flat_scaled h.positive] at h₀
  rw [Schwarzschild.costIntegral,error,abs_le]
  constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem reciprocal (ho : Outgoing P) (ha : a ≤ 1) :
    |(P.N a)⁻¹ - 1 + π*k*m + 11/3*k^2*m^2*log (1/a)| ≤
      a^2*(k^2+error k) := by
  have he := h.cost_integral ha
  have hp := h.pos
  have hk := h.positive
  have hh : 0 ≤ error k := by unfold error bounded force; positivity
  have hu := mul_le_mul h.inside.le he (abs_nonneg _) hp.le
  rw [Schwarzschild.inverse_density w h.wall ho h.mass hk h.inside
    (by linarith [h.mass,h.gap])]
  conv_lhs at hu => lhs; rw [← abs_of_nonneg h.mass]
  rw [← abs_mul] at hu
  unfold Schwarzschild.costIntegral drift at hu
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,sq_nonneg (k*a)]

end Cut
end HawkingRadiation.ReferenceWave.Outer
