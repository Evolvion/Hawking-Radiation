import HawkingRadiation.HotPhysicalExterior
import HawkingRadiation.FarGeometry

/-!
# An integrated speed bound from the dominant energy condition

A single radial primitive bounds the integrated optical speed by
(2 + τ) / 6 in horizon units. Its derivative has two explicitly signed
error terms. It is exact for a Reissner–Nordström exterior. This improves
the unweighted transmission log budget without a speed discretization.
-/
noncomputable section
namespace HawkingRadiation.Uniform
open MeasureTheory Set Real Filter Transfer
open scoped Topology

def reserve (e : Exterior) (r : ℝ) :=
  (e.g r/2 + e.A r*(1+2*e.P r)/6 + e.A r/3)/r + (1-e.A r)/3

lemma reserve_start (e : Exterior) : reserve e 1 = (2+e.τ)/6 := by
  rw [reserve,Exterior.g,e.horizon,Exterior.τ]
  ring

lemma reserve_nonneg (e : Exterior) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ reserve e r := by
  have hr' := zero_lt_one.trans_le hr
  have he : reserve e r = e.g r/r + e.dip r/(6*r^2) + (1-e.A r)/3 := by
    unfold reserve Exterior.dip Exterior.g
    field_simp
    ring
  rw [he]
  have hg : 0 ≤ e.g r := mul_nonneg (e.A_pos hr).le (e.f_nonneg hr)
  have hd := e.dip_pos hr
  have ha := sub_nonneg.mpr (e.lapse_le_one hr)
  positivity

lemma reserve_cont (e : Exterior) : ContinuousOn (reserve e) (Ici 1) := by
  have hA := e.cA
  have hf := e.cf
  have hP := e.cP
  unfold reserve Exterior.g
  refine ContinuousOn.add (ContinuousOn.div ?_ continuousOn_id
    (fun _ hr => (zero_lt_one.trans_le (mem_Ici.mp hr)).ne')) ?_ <;> fun_prop

theorem reserve_slope (e : Exterior) {r : ℝ} (hr : 1 < r) :
    ∃ d, HasDerivAt (reserve e) d r ∧ d ≤ -(e.g r/r^2) := by
  have hr₀ := zero_lt_one.trans hr
  have hf := e.f_pos hr
  have hu := e.U_nonneg hr
  have hv := e.V_nonneg hr.le
  have ha := e.A_pos hr.le
  have ht : 0 ≤ r-1-e.f r := by
    have hh := e.f_upper hr.le
    rw [le_sub_comm,div_le_iff₀ hr₀] at hh
    apply nonneg_of_mul_nonneg_right _ hr₀
    nlinarith [sq_nonneg (r-1)]
  refine ⟨-(e.g r/r^2) - e.A r*(e.V r+(r-1-e.f r)*e.U r)/(3*r^2),?_,
    sub_le_self _ (by positivity)⟩
  have hq := (e.dA hr).fun_mul (((e.dP hr).const_mul 2).const_add 1)
  have ht' := (((e.dg hr).div_const 2).fun_add (hq.div_const 6)).fun_add ((e.dA hr).div_const 3)
  refine ((ht'.fun_div (hasDerivAt_id' r) hr₀.ne').fun_add
    (((e.dA hr).const_sub 1).div_const 3)).congr_deriv ?_
  unfold Exterior.g Exterior.U Exterior.V
  field_simp
  ring

lemma reserve_le (e : Exterior) {r : ℝ} (hr : 1 ≤ r) : reserve e r ≤ (2+e.τ)/6 := by
  have hh : MonotoneOn (fun r => -reserve e r) (Ici 1) := by
    apply monotone_from_horizon (reserve_cont e).neg
    intro x hx
    obtain ⟨d,hd,hu⟩ := reserve_slope e hx
    exact ⟨_,hd.neg,neg_nonneg.mpr (hu.trans
      (neg_nonpos.mpr (div_nonneg (e.speed_bounds hx).1.le (sq_nonneg _))))⟩
  rw [← reserve_start]
  exact neg_le_neg_iff.mp (hh (mem_Ici.mpr le_rfl) hr hr)

private lemma energy_slope {σ R g : ℝ} (hs : 0 < σ) (hR : 0 < R)
    (hg : 0 < g) (a b : ℝ) :
    2*a*(b/R) + 2*b*(a/R-2*σ*b/g) ≤ (a^2+b^2)*(g/(σ*R^2)) := by
  apply le_of_sub_nonneg
  rw [show (a^2+b^2)*(g/(σ*R^2)) - (2*a*(b/R) + 2*b*(a/R-2*σ*b/g)) =
    ((g*a-2*σ*R*b)^2+(g*b)^2)/(g*σ*R^2) by field_simp; ring]
  positivity

theorem ImaginaryLead.warm_bound {t σ : ℝ} (h : ImaginaryLead t σ)
    (ht : 0 < t) (hs : 0 < σ) (e : Exterior) (hg : h.g = thermal e t) :
    σ * log (h.a h.X) ≤ (2+e.τ)/(12*t) := by
  let H (R : ℝ) := reserve e (R/t)/(σ*t)
  let E (R : ℝ) := (h.a R^2+h.b R^2)*exp (H R)
  have hp (R : ℝ) (hr : R ∈ Icc h.B h.X) : 1 ≤ R/t := (one_le_div ht).mpr (h.left.trans hr.1)
  have hc : ContinuousOn H (Icc h.B h.X) :=
    ((reserve_cont e).comp (continuousOn_id.div_const t) hp).div_const _
  have he : ContinuousOn E (Icc h.B h.X) :=
    ((h.ca.pow 2).add (h.cb.pow 2)).mul (continuous_exp.comp_continuousOn hc)
  have hd (R : ℝ) (hr : R ∈ Ioo h.B h.X) : ∃ d, HasDerivAt E d R ∧ d ≤ 0 := by
    have hR := ht.trans (h.left.trans_lt hr.1)
    obtain ⟨d,hd,hh⟩ := reserve_slope e ((one_lt_div ht).mpr (h.left.trans_lt hr.1))
    have hD : HasDerivAt H (d*(1/t)/(σ*t)) R :=
      (hd.comp R ((hasDerivAt_id' R).div_const t)).div_const _
    have hl : d*(1/t)/(σ*t) ≤ -(h.g R/(σ*R^2)) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
        (by positivity)).trans_eq ?_
      rw [hg,thermal]
      field_simp
    have ha := ((h.da R hr).fun_pow 2).add ((h.db R hr).fun_pow 2)
    refine ⟨_,ha.fun_mul hD.exp,?_⟩
    norm_num
    have h₁ := mul_le_mul_of_nonneg_right
      (energy_slope hs hR (h.speed R hr).1 (h.a R) (h.b R)) (exp_pos (H R)).le
    have h₂ := mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (h.a R^2+h.b R^2)*exp (H R))
    rw [one_div] at h₂
    linarith only [h₁,h₂]
  have hm : AntitoneOn E (Icc h.B h.X) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) he
    · rw [interior_Icc]
      exact fun _ hr => (hd _ hr).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro R hr
      obtain ⟨_,h₁,h₂⟩ := hd R hr
      rwa [h₁.deriv]
  have hx := hm (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order
  unfold E at hx
  rw [h.a₀,h.b₀,one_pow,zero_pow (by decide : 2 ≠ 0),add_zero,one_mul] at hx
  have h₁ : 1 ≤ exp (H h.X) := one_le_exp_iff.mpr (div_nonneg
    (reserve_nonneg e (hp _ (right_mem_Icc.mpr h.order))) (by positivity))
  have h₂ : H h.B ≤ (2+e.τ)/6/(σ*t) := div_le_div_of_nonneg_right
    (reserve_le e (hp _ (left_mem_Icc.mpr h.order))) (by positivity)
  have h₃ := (le_mul_of_one_le_right (by positivity : 0 ≤ h.a h.X^2+h.b h.X^2) h₁).trans
    (hx.trans (exp_le_exp.mpr h₂))
  by_cases hn : h.a h.X = 0
  · have := e.temperature.1
    rw [hn,log_zero,mul_zero]
    positivity
  have hl := (log_le_iff_le_exp (sq_pos_of_ne_zero hn)).mpr
    ((le_add_of_nonneg_right (sq_nonneg _)).trans h₃)
  rw [log_pow] at hl
  norm_num at hl
  field_simp at hl ⊢
  linarith

end HawkingRadiation.Uniform
