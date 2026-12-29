import HawkingRadiation.ChargedFamily

/-! # An exact inverse-density identity with the charge term -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

def bracket (τ u : ℝ) := 8-15*mass τ*u+12*charge τ*u^2
def coeff (τ u : ℝ) := mass τ*(3-4*mass τ*u)-charge τ*u*bracket τ u

variable {e : Exterior} {t τ k D N r : ℝ}

def cost (τ : ℝ) (w : Probe e t k D N) (r : ℝ) :=
  coeff τ (t/r)*(1-w.w.u r^2)/r^2

def correction (t τ r : ℝ) := t*mass τ/r-2*t^2*charge τ/r^2

def adjusted (τ : ℝ) (w : Probe e t k D N) (r : ℝ) :=
  k^2*w.w.freeEnergy r-thermal e t r^2+
    correction t τ r*thermal e t r*(1-w.w.u r^2)

namespace Cut
variable {w : Probe e t k D N} (h : Cut w τ)
include h

theorem ratio (hr : t*12 ≤ r) : t/r ∈ Icc (0:ℝ) (1/12) := by
  have ht := h.time
  have hp := ht.trans (h.wall.trans_le hr)
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem bracket_mem (hr : t*12 ≤ r) : bracket τ (t/r) ∈ Icc 0 9 := by
  have hx := h.ratio hr
  have hm := mul_le_mul h.M.2 hx.2 hx.1 (by norm_num)
  have hl := mul_nonneg (zero_le_one.trans h.M.1) hx.1
  have hv := mul_le_mul h.q.2 (pow_le_pow_left₀ hx.1 hx.2 2) (sq_nonneg _) zero_le_one
  have hu := mul_nonneg h.q.1 (sq_nonneg (t/r))
  unfold bracket
  constructor <;> linarith only [hm,hl,hv,hu]

theorem coeff_mem (hr : t*12 ≤ r) : coeff τ (t/r) ∈ Icc 0 6 := by
  have hx := h.ratio hr
  have hb := h.bracket_mem hr
  have hm := mul_le_mul h.M.2 hx.2 hx.1 (by norm_num)
  have hl := mul_nonneg (zero_le_one.trans h.M.1) hx.1
  have hv := mul_le_mul (mul_le_mul h.q.2 hx.2 hx.1 zero_le_one) hb.2 hb.1
    (by norm_num)
  have hu := mul_nonneg (mul_nonneg h.q.1 hx.1) hb.1
  have hp : 2 ≤ 3-4*mass τ*(t/r) := by linarith only [hm]
  have hp' : 3-4*mass τ*(t/r) ≤ 3 := by linarith only [hl]
  unfold coeff
  constructor
  · linarith only [hv,mul_le_mul h.M.1 hp (by norm_num) (zero_le_one.trans h.M.1)]
  linarith only [hu,mul_le_mul h.M.2 hp' (by linarith : 0 ≤ 3-4*mass τ*(t/r)) (by norm_num)]

theorem field (hr : t*12 ≤ r) : |w.w.u r-1| ≤ k^2*r^2 := by
  have hu := w.reflect.field_lower (thermal_speed _ h.time) h.freq h.wall
    (by norm_num : (0:ℝ) < 1/2) (fun _ hz => h.half hz.1) (right_mem_Icc.mpr hr)
  have hv := (w.reflect.component_bounds (thermal_speed _ h.time) h.wall hr).1
  norm_num at hu
  rw [abs_le]
  constructor <;> linarith only [hu,(abs_le.mp hv).2,sq_nonneg (k*r)]

theorem squared (hr : t*12 ≤ r) : 1-w.w.u r^2 ∈ Icc 0 1 ∧ |1-w.w.u r^2| ≤ 2*k^2*r^2 := by
  have hh := (w.reflect.component_bounds (thermal_speed _ h.time) h.wall hr).1
  have hv := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,one_pow] at hv
  refine ⟨⟨sub_nonneg.mpr hv,sub_le_self _ (sq_nonneg _)⟩,?_⟩
  rw [show 1-w.w.u r^2=(1+w.w.u r)*(1-w.w.u r) by ring,abs_mul,abs_sub_comm]
  exact (mul_le_mul ((abs_add_le ..).trans (by linarith [abs_one (α := ℝ)]))
    (h.field hr) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem cost_bound (hr : t*12 ≤ r) : cost τ w r ∈ Icc 0 (6/r^2) := by
  have hc := h.coeff_mem hr
  have hu := (h.squared hr).1
  exact ⟨div_nonneg (mul_nonneg hc.1 hu.1) (sq_nonneg _),div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right hc.1 hu.2).trans hc.2) (sq_nonneg _)⟩

theorem cost_cont : ContinuousOn (cost τ w) (Ici (t*12)) := by
  intro r hr
  have hp := h.time.trans (h.wall.trans_le hr)
  have hc := (w.w.du (h.wall.trans_le hr)).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold cost coeff bracket
  fun_prop (disch := positivity)

theorem integral_bound : IntegrableOn (cost τ w) (Ioi (t*12)) ∧
    (∫ r in Ioi (t*12), cost τ w r) ∈ Icc 0 (1/(2*t)) := by
  have ht := h.time
  have ha := ht.trans h.wall
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) ha).const_mul 6
  have he : ∀ᵐ r ∂volume.restrict (Ioi (t*12)), ‖cost τ w r‖ ≤ 6*r^(-2:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hc := h.cost_bound (le_of_lt hr)
    rw [Real.norm_of_nonneg hc.1,rpow_neg (ha.trans hr).le,rpow_two,← div_eq_mul_inv]
    exact hc.2
  refine ⟨hi.mono' ((h.cost_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi) he, setIntegral_nonneg measurableSet_Ioi
      (fun _ hx => (h.cost_bound (le_of_lt hx)).1),?_⟩
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi he).trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [rpow_neg ha.le]
  field_simp
  ring

theorem derivative (hr : t*12 ≤ r) :
    HasDerivAt (thermal e t) (correction t τ r/r) r := by
  have hp := h.time.trans (h.wall.trans_le hr)
  have hi := hasDerivAt_id' r
  apply ((((hasDerivAt_const _ (t*mass τ)).fun_div hi hp.ne').const_sub 1).fun_add
    ((hasDerivAt_const _ (t^2*Charged.charge τ)).fun_div (hi.fun_pow 2)
      (sq_pos_of_pos hp).ne')).congr_of_eventuallyEq
    (.of_forall fun x => h.speed_eq x) |>.congr_deriv
  unfold correction
  field_simp
  ring

theorem dcorr (hr : t*12 ≤ r) :
    HasDerivAt (correction t τ) (-t*mass τ/r^2+4*t^2*Charged.charge τ/r^3) r := by
  have hp := h.time.trans (h.wall.trans_le hr)
  have hi := hasDerivAt_id' r
  apply (((hasDerivAt_const _ (t*mass τ)).fun_div hi hp.ne').fun_sub
    ((hasDerivAt_const _ (2*t^2*Charged.charge τ)).fun_div (hi.fun_pow 2)
      (sq_pos_of_pos hp).ne')).congr_deriv
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem dadjusted (hr : t*12 ≤ r) :
    HasDerivAt (adjusted τ w) (-t*cost τ w r) r := by
  have hg := thermal_speed e h.time
  have hd := h.derivative hr
  have hr' := h.wall.trans_le hr
  have hp := h.time.trans hr'
  have hk := h.freq
  have hs := hg.pos hr'
  apply ((((w.w.dfreeEnergy hg hk hr').const_mul (k^2)).fun_sub (hd.fun_pow 2)).fun_add
    (((h.dcorr hr).fun_mul hd).fun_mul (((w.w.du hr').fun_pow 2).const_sub 1))).congr_deriv
  rw [hd.deriv]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  unfold Wave.Y Wave.Z cost coeff bracket
  field_simp
  rw [h.speed_eq]
  unfold correction
  field_simp
  ring

theorem energy_top : Tendsto (adjusted τ w) atTop (𝓝 (N⁻¹-1)) := by
  have ht := (tendsto_id (α := ℝ)).const_div_atTop (t*mass τ)
  have hq := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).const_div_atTop
    (t^2*Charged.charge τ)
  have hg : Tendsto (thermal e t) atTop (𝓝 1) := by
    have hu := (ht.const_sub 1).add hq
    rw [sub_zero,add_zero] at hu
    exact hu.congr' (.of_forall fun x => (h.speed_eq x).symm)
  have hc : Tendsto (correction t τ) atTop (𝓝 0) := by
    have hu := ht.sub (hq.const_mul 2)
    rw [mul_zero,sub_zero] at hu
    apply hu.congr'
    filter_upwards with x
    unfold correction
    rw [id]
    ring
  have hh := hc.mul hg
  rw [zero_mul] at hh
  have he : Tendsto (fun r => correction t τ r*thermal e t r*(1-w.w.u r^2)) atTop (𝓝 0) := by
    refine hh.zero_mul_isBoundedUnder_le ⟨1,eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (t*12)] with x hx
    have hu := (h.squared hx).1
    rw [Function.comp_apply, Real.norm_of_nonneg hu.1]
    exact hu.2
  have hs := ((w.outgoing.reflecting_energy w.reflect h.time.le h.wall).sub (hg.pow 2)).add he
  rw [one_pow,add_zero,w.density] at hs
  exact hs

theorem inverse : N⁻¹ = 1+(k*(t*12))^2-t*(∫ r in Ioi (t*12), cost τ w r) := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => h.dadjusted hx) (h.integral_bound.1.const_mul (-t)) h.energy_top
  have hk := h.freq
  have he : adjusted τ w (t*12) = (k*(t*12))^2 := by
    unfold adjusted Wave.freeEnergy Wave.Y Wave.Z
    rw [w.reflect.1,w.reflect.2]
    field_simp
    ring
  rw [integral_const_mul,he] at hh
  linarith

theorem density_mem : N ∈ Ioc (0:ℝ) 2 := by
  have hp : 0 < N := by
    rw [← w.density]
    exact w.outgoing.N_pos h.time.le h.freq h.wall
  refine ⟨hp,?_⟩
  have hh := mul_le_mul_of_nonneg_left h.integral_bound.2.2 h.time.le
  rw [show t*(1/(2*t))=1/2 by have := h.time; field_simp] at hh
  have hi : 1/2 ≤ N⁻¹ := by rw [h.inverse]; linarith only [hh,sq_nonneg (k*(t*12))]
  rw [← one_div,one_div_le_one_div (by norm_num) hp] at hi
  exact hi

end Cut
end HawkingRadiation.Charged
