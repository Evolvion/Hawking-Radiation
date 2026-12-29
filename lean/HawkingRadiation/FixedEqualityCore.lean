import HawkingRadiation.FixedEqualityProfile
import HawkingRadiation.FixedEqualityLimit
import HawkingRadiation.SupportEquality

/-! # The short core between the moving and fixed radii

A lapse-weighted pressure has derivative bounded below by a multiple
of the lapse derivative. The pressure floor at the moving cut therefore
propagates to the fixed cut and determines the mass throughout the gap.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Stability HawkingRadiation.Uniform

namespace Fixed

def B (e : Exterior) (r : ℝ) : ℝ := e.A r * e.W r
def C (e : Exterior) (r : ℝ) : ℝ := 5*r*e.M r-4*r^2

variable {a b q r : ℝ}

theorem dB (e : Exterior) (hr : 1 < r) : HasDerivAt (B e)
    (C e r * deriv e.A r + 2*r*e.A r*e.V r) r := by
  apply ((e.dA hr).mul (e.dW hr)).congr_deriv
  rw [(e.dA hr).deriv]
  have hp := zero_lt_one.trans hr
  unfold C Exterior.M Exterior.W Exterior.U
  field_simp
  ring

theorem dC (e : Exterior) (hr : 1 < r) : HasDerivAt (C e)
    (5*e.M r+10*r*e.E r-8*r) r := by
  apply ((((hasDerivAt_id' r).const_mul 5).mul (e.dM hr)).sub
    (((hasDerivAt_id' r).pow 2).const_mul 4)).congr_deriv
  ring

theorem mono {u : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, ∃ d, HasDerivAt u d x ∧ 0 ≤ d) : MonotoneOn u (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun _ hx => (hu _ hx).choose_spec.1.continuousAt.continuousWithinAt
  · exact fun _ hx =>
      (hu _ (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  intro x hx
  obtain ⟨d,h,h'⟩ := hu x (interior_subset hx)
  rwa [h.deriv]

theorem dA_nn (e : Exterior) (hr : 1 < r) : 0 ≤ deriv e.A r := by
  rw [(e.dA hr).deriv]
  exact div_nonneg (mul_nonneg (e.A_pos hr.le).le (e.U_nonneg hr)) (zero_lt_one.trans hr).le

theorem low_mono (e : Exterior) (ha : 1 < a) :
    MonotoneOn (fun r => B e r+5*e.A r) (Icc a (101/100)) := by
  apply mono
  intro r hr
  have hp := ha.trans_le hr.1
  have hd := (e.dA hp).differentiableAt.hasDerivAt
  refine ⟨_,(dB e hp).fun_add (hd.const_mul 5),?_⟩
  have hc : 0 ≤ C e r+5 := by
    unfold C
    nlinarith only [mul_nonneg (show 0 ≤ 5*r by linarith)
      (sub_nonneg.mpr (e.mass_ge_one hp.le)),
      mul_nonneg (show 0 ≤ 101/100-r by linarith [hr.2]) (show 0 ≤ r+1 by linarith),hp]
  have hv := e.V_nonneg hp.le
  have hA := e.A_pos hp.le
  have hp' := zero_lt_one.trans hp
  linarith only [mul_nonneg hc (dA_nn e hp),show 0 ≤ 2*r*e.A r*e.V r by positivity]

theorem mass_mono (e : Exterior) (ha : 1 < a)
    (h : ∀ r ∈ Icc a b, q*e.A r ≤ B e r) :
    MonotoneOn (fun r => e.M r+q/r) (Icc a b) := by
  apply mono
  intro r hr
  have hp := ha.trans_le hr.1
  have hp' := zero_lt_one.trans hp
  have hq : q ≤ r^2*e.Q r :=
    le_of_mul_le_mul_left ((mul_comm _ _).le.trans (h _ hr)) (e.A_pos hp.le)
  refine ⟨_,(e.dM hp).fun_add ((hasDerivAt_const _ q).fun_div
    (hasDerivAt_id' r) hp'.ne'),?_⟩
  field_simp
  linarith only [hq,mul_le_mul_of_nonneg_left (e.Q_le hp.le) (sq_nonneg r)]

variable [Calibration]

theorem short_core (hr : r ≤ 101/100) : A r = frameA ∧ M r = 2-1/r ∧ W r = 1 :=
  core (by linarith only [(radius_mem (right_mem_Icc.mpr (by norm_num))).1,hr])

end Fixed

namespace ColdLimit

variable [Calibration] {e : ℕ → Exterior} (h : ColdLimit e atTop frameA frameM)
    {ρ ε : ℝ}

open Fixed

include h

theorem outer_fields (hρ : 60 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (101/100) ρ,
      |(e n).A x-A x| < ε ∧ |(e n).M x-M x| < ε := by
  obtain ⟨s,hs,hh⟩ := (eventually_small.and (Ioo_mem_nhdsGT
    (by positivity : 0 < ε/58))).exists
  filter_upwards [h.contact_near hρ hs] with n hn x hx
  have hu := outer_estimate hn hx
  constructor <;> linarith only [hu.1,hu.2,hh.1,hh.2]

theorem pressure_floor (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc (1+h.offset n) (101/100),
      (1-ε)*(e n).A r ≤ B (e n) r := by
  let t := h.offset
  have hz : Tendsto (fun n => (e n).A (1+t n) - ((e n).τ + 7*t n))
      atTop (𝓝 frameA) := by
    simpa only [mul_zero,add_zero,sub_zero] using h.moving.sub
      ((show Tendsto (fun n => (e n).τ) atTop (𝓝 0) from h.temperature).add (h.offset_limit.const_mul 7))
  have hk := ((hz.add (h.moving.const_mul 5)).sub (h.contact_fixed.const_mul 5)).sub h.contact_fixed
  rw [add_sub_cancel_right,sub_self] at hk
  have hl := hk.add (h.moving.const_mul ε)
  rw [zero_add] at hl
  filter_upwards [h.offset_pos,hz.eventually_const_lt frameA_pos,hl.eventually_const_lt (mul_pos hε frameA_pos)]
    with n hp₀ hn hu r hr
  let a := 1+t n
  have ht : 1 < a := lt_add_of_pos_right _ hp₀
  have hc := (e n).pressure_estimate ht.le
  have hi : a-1=t n := by unfold a; ring
  rw [hi] at hc
  change 0 < (e n).A a - ((e n).τ + 7*t n) at hn
  change 0 < (e n).A a - ((e n).τ + 7*t n) + 5*(e n).A a - 5*(e n).A (101/100)
    - (e n).A (101/100) + ε*(e n).A a at hu
  have hp := (e n).A_pos ht.le
  have hq : 0 ≤ (e n).A a*(e n).Q a := by linarith
  have hb : (e n).A a*(e n).Q a ≤ B (e n) a := by
    unfold B Exterior.W
    nlinarith only [mul_nonneg (show 0 ≤ a^2-1 by nlinarith) hq]
  have hd := Fixed.low_mono (e n) ht (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  have hm := (e n).lapse_mono ht.le (ht.le.trans hr.1) hr.1
  have hf := (e n).lapse_mono (ht.le.trans hr.1) (by norm_num) hr.2
  linarith only [hc,hu,hb,hd,hf,mul_le_mul_of_nonneg_left hm hε.le]


theorem moving_fields (hρ : 60 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (1+h.offset n) ρ,
      |(e n).A x-A x| < ε ∧ |(e n).M x-M x| < ε := by
  let t := h.offset
  have hr : Tendsto (fun n => (1-ε/3)/(1+t n)) atTop (𝓝 (1-ε/3)) := by
    simpa only [add_zero,div_one,Pi.div_def,t] using (tendsto_const_nhds (x := 1-ε/3)).div
      (h.offset_limit.const_add 1) (show (1:ℝ)+0 ≠ 0 by norm_num)
  filter_upwards [h.offset_pos,h.pressure_floor (by positivity : 0 < ε/3),
    h.outer_fields hρ (by positivity : 0 < ε/3),
    h.moving.eventually_const_lt (show frameA-ε < frameA by linarith),
    hr.eventually_const_lt (show 1-ε < 1-ε/3 by linarith)] with n hp₀ hp ho ha hv x hx
  rcases le_total (101/100) x with hl|hl
  · have hh := ho x ⟨hl,hx.2⟩
    constructor <;> linarith only [hh.1,hh.2,hε]
  have hb : (101/100:ℝ) ∈ Icc (101/100:ℝ) ρ := ⟨le_rfl,by linarith⟩
  have hh := ho _ hb
  rw [(short_core le_rfl).1,(short_core le_rfl).2.1] at hh
  rw [(short_core hl).1,(short_core hl).2.1]
  have ht : 1 < 1+t n := lt_add_of_pos_right _ hp₀
  have hx' := ht.le.trans hx.1
  have hi := hx.1.trans hl
  constructor
  · have hm := (e n).lapse_mono ht.le hx' hx.1
    have hf := (e n).lapse_mono hx' (by norm_num) hl
    rw [abs_lt]
    constructor <;> linarith only [ha,hm,hf,(abs_lt.mp hh.1).2,hε]
  have hm := Fixed.mass_mono (e n) ht hp
  have hu := hm (left_mem_Icc.mpr hi) ⟨hx.1,hl⟩ hx.1
  have hw := hm ⟨hx.1,hl⟩ (right_mem_Icc.mpr hi) hl
  have hdiv : (1-ε/3)/x = 1/x - ε/3/x := sub_div _ _ _
  dsimp only at hu hw
  rw [hdiv] at hu hw
  rw [abs_lt]
  constructor
  · linarith only [hu,(e n).mass_ge_one ht.le,hv,
      show 0 ≤ ε/3/x from div_nonneg (by positivity) (by linarith)]
  linarith only [hw,(abs_lt.mp hh.2).2,div_le_self (by positivity : 0 ≤ ε/3) hx',hε]

theorem fixed_geometry {a b : ℝ} (ha : 1 < a) :
    TendstoUniformlyOn (fun n => (e n).A) A atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (e n).M) M atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (e n).f) f atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (e n).g) g atTop (Icc a b) := by
  have aux (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ x ∈ Icc a b,
        dist (A x) ((e n).A x) < ε ∧ dist (M x) ((e n).M x) < ε ∧
        dist (f x) ((e n).f x) < ε ∧ dist (g x) ((e n).g x) < ε := by
    filter_upwards [h.moving_fields (le_max_left 60 b) (half_pos hε),
      h.offset_limit.eventually_lt_const (sub_pos.mpr ha)] with n hn ht x hx
    have he' := hn x ⟨(lt_sub_iff_add_lt'.mp ht).le.trans hx.1,hx.2.trans (le_max_right _ _)⟩
    have hp := ha.trans_le hx.1
    have hp' := zero_lt_one.trans hp
    have hf : |(e n).f x-f x| < ε/2 := by
      have hh : (e n).f x-f x = (M x-(e n).M x)/x := by
        unfold f Exterior.M
        field_simp
        ring
      rw [hh,abs_div,abs_of_pos hp',abs_sub_comm]
      exact (div_le_self (abs_nonneg _) hp.le).trans_lt he'.2
    have hg : |(e n).g x-g x| < ε := by
      have hh : (e n).g x-g x =
          ((e n).A x-A x)*(e n).f x+A x*((e n).f x-f x) := by
        unfold g Exterior.g
        ring
      rw [hh]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ((e n).f_nonneg hp.le),
        abs_of_pos (frameA_pos.trans_le (lapse_bounds x).1)]
      linarith only [he'.1,hf,mul_le_of_le_one_right
        (abs_nonneg ((e n).A x-A x)) ((e n).f_lt_one hp.le).le,
        mul_le_of_le_one_left (abs_nonneg ((e n).f x-f x)) (lapse_bounds x).2]
    simp only [Real.dist_eq]
    rw [abs_sub_comm (A x),abs_sub_comm (M x),abs_sub_comm (f x),abs_sub_comm (g x)]
    exact ⟨he'.1.trans (half_lt_self hε),he'.2.trans (half_lt_self hε),
      hf.trans (half_lt_self hε),hg⟩
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩ <;>
      filter_upwards [aux ε hε] with n hn x hx
  · exact (hn x hx).1
  · exact (hn x hx).2.1
  · exact (hn x hx).2.2.1
  · exact (hn x hx).2.2.2

end ColdLimit

open Fixed in
theorem Cold.fixed_geometry {e : ℕ → Exterior} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) {a b : ℝ} (ha : 1 < a) :
    TendstoUniformlyOn (fun n => (e n).A) A atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (e n).M) M atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (e n).f) f atTop (Icc a b) ∧
    TendstoUniformlyOn (fun n => (e n).g) g atTop (Icc a b) := by
  have c : ColdLimit e atTop frameA frameM := h.optimal_limit he
  exact c.fixed_geometry ha

end HawkingRadiation
