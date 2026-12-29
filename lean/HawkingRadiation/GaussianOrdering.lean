import HawkingRadiation.GaussianPositive
import HawkingRadiation.HotPoisson

/-! Gaussian ordering from complete monotonicity of the imaginary-axis
amplitude difference. The Laplace identity uses the finite-lead Poisson
formula and an absolutely convergent change of integration order. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

def probability (A : ℂ → ℂ) (k : ℝ) := 1/‖A k‖^2

def averagedLoss (A : ℂ → ℂ) (u : ℝ) :=
  ∫ k in Ioi 0, exp (-u*k^2)*(-log (probability A k))

private def F (A : ℂ → ℂ) (x k u : ℝ) :=
  exp (-(x+k^2)*u)*(-log (probability A k))

namespace BoundedAmplitude
variable {A : ℂ → ℂ} (h : BoundedAmplitude A)
include h

lemma probability_range (k : ℝ) : probability A k ∈ Ioc 0 1 := by
  have he := h.lower k (by simp)
  have he' : 1 ≤ ‖A k‖^2 := by nlinarith
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le he'),
    (div_le_one (zero_lt_one.trans_le he')).mpr he'⟩

lemma measurable_probability : Measurable (probability A) := by
  have ha : Continuous (fun k : ℝ => A k) := continuous_iff_continuousAt.mpr
    (fun k => (h.analytic k (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt)
  exact measurable_const.div (ha.norm.measurable.pow_const 2)

lemma bounded_loss : ∃ C : ℝ, ∀ k, ‖-log (probability A k)‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.upper
  refine ⟨2*log C,fun k => ?_⟩
  have he := h.probability_range k
  rw [Real.norm_eq_abs,abs_of_nonneg (neg_nonneg.mpr (log_nonpos he.1.le he.2)),
    probability,one_div,log_inv,neg_neg,log_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (log_le_log
    (zero_lt_one.trans_le (h.lower k (by simp))) (hC k (by simp))) (by norm_num)

lemma average_continuous {u : ℝ} (hu : 0 < u) : ContinuousAt (averagedLoss A) u := by
  obtain ⟨C,hC⟩ := h.bounded_loss
  have hm := h.measurable_probability
  have hi : IntegrableOn (fun k => exp (-(u/2)*k^2)*C) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (half_pos hu)).mul_const C).integrableOn
  refine continuousAt_of_dominated (F := fun x k => exp (-x*k^2)*(-log (probability A k)))
    (.of_forall fun x => Measurable.aestronglyMeasurable (by fun_prop)) ?_ hi
    (.of_forall fun _ => by fun_prop)
  filter_upwards [Ioi_mem_nhds (half_lt_self hu)] with x hx
  refine .of_forall fun k => ?_
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (le_of_lt hx)) (sq_nonneg _))) (hC k) (norm_nonneg _) (exp_pos _).le

lemma log_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun k => gauss s k*log (probability A k)) (Ioi 0) := by
  obtain ⟨C,hC⟩ := h.bounded_loss
  have hm := h.measurable_probability
  refine ((gauss_integrable hs).mul_const C).mono'
    (Measurable.aestronglyMeasurable (by unfold gauss; fun_prop)) (.of_forall fun k => ?_)
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ gauss s k from (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left (by simpa only [norm_neg] using hC k) (exp_pos _).le

omit h in
private lemma integral_F {x : ℝ} (hx : 0 < x) (A : ℂ → ℂ) (k : ℝ) :
    (∫ u in Ioi 0, F A x k u) = poissonLoss (√x) (probability A) k/x := by
  unfold F poissonLoss
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)),mul_zero,exp_zero,sq_sqrt hx.le]
  field_simp

private lemma integrable_F {x : ℝ} (hx : 0 < x) :
    Integrable (Function.uncurry (F A x))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm := h.measurable_probability
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable
    (by unfold Function.uncurry F; fun_prop))).2 ⟨?_, ?_⟩
  · exact .of_forall fun k => (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr
      (show 0 < x+k^2 by positivity)) 0).mul_const (-log (probability A k))
  · have hi := (h.poisson (sqrt_pos.mpr hx) (G := probability A) (fun _ _ => rfl)).1
    refine (hi.div_const x).congr (.of_forall fun k => ?_)
    dsimp only [Function.uncurry]
    rw [← integral_F hx]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have hp := h.probability_range k
    exact (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le
      (neg_nonneg.mpr (log_nonpos hp.1.le hp.2)))).symm

theorem laplace_average {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => exp (-x*u)*averagedLoss A u) (Ioi 0) ∧
    laplace (averagedLoss A) x = π*log ‖A (Complex.I*√x)‖/√x := by
  have hi := h.integrable_F hx
  have he (u : ℝ) : exp (-x*u)*averagedLoss A u = ∫ k in Ioi 0, F A x k u := by
    unfold averagedLoss F
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k _
    dsimp only
    rw [← mul_assoc,← exp_add]
    ring_nf
  constructor
  · simp_rw [he]
    exact hi.integral_prod_right
  · unfold laplace
    simp_rw [he]
    rw [← integral_integral_swap hi]
    simp_rw [integral_F hx]
    rw [integral_div,(h.poisson (sqrt_pos.mpr hx) (G := probability A) (fun _ _ => rfl)).2]
    have hs := sqrt_pos.mpr hx
    field_simp
    rw [sq_sqrt hx.le]
    ring

end BoundedAmplitude

lemma averagedLoss_cost {s : ℝ} (hs : 0 < s) (A : ℂ → ℂ) :
    averagedLoss A (1/s^2) = cost s (probability A) := by
  unfold averagedLoss cost gauss
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro k _
  dsimp only
  rw [show -(1/s^2)*k^2 = -(k/s)^2 by field_simp,mul_neg]

def imaginaryDifference (A B : ℂ → ℂ) (x : ℝ) :=
  (log ‖A (Complex.I*√x)‖ - log ‖B (Complex.I*√x)‖)/√x

/-- It suffices to establish positivity of differences on the imaginary axis.
The comparison then holds for every Gaussian scale. -/
theorem gaussian_ordering_of_diff {A B : ℂ → ℂ} (ha : BoundedAmplitude A)
    (hb : BoundedAmplitude B) (h : DifferencePositive (imaginaryDifference A B))
    {s : ℝ} (hs : 0 < s) : cost s (probability B) ≤ cost s (probability A) := by
  let G (u : ℝ) := averagedLoss A u - averagedLoss B u
  have he (x u : ℝ) :
      exp (-x*u)*G u = exp (-x*u)*averagedLoss A u - exp (-x*u)*averagedLoss B u :=
    mul_sub _ _ _
  have hi (x : ℝ) (hx : 0 < x) : IntegrableOn (fun u => exp (-x*u)*G u) (Ioi 0) := by
    simp_rw [he]
    exact (ha.laplace_average hx).1.sub (hb.laplace_average hx).1
  have hm : DifferencePositive (laplace G) := by
    have hex (x : ℝ) (hx : 0 < x) : laplace G x = π * imaginaryDifference A B x := by
      unfold laplace
      simp_rw [he]
      rw [integral_sub (ha.laplace_average hx).1 (hb.laplace_average hx).1]
      change laplace (averagedLoss A) x - laplace (averagedLoss B) x = _
      rw [(ha.laplace_average hx).2,(hb.laplace_average hx).2]
      unfold imaginaryDifference
      ring
    intro x d hx hd n i
    simp_rw [hex _ (grid_pos hx hd _)]
    rw [diff_scale]
    exact mul_nonneg pi_pos.le (h x d hx hd _ _)
  have hu : 0 < 1/s^2 := by positivity
  have ht := inverse_laplace_nonneg hi hm hu
    ((ha.average_continuous hu).sub (hb.average_continuous hu))
  unfold G at ht
  rw [averagedLoss_cost hs, averagedLoss_cost hs] at ht
  exact sub_nonneg.mp ht

theorem gaussian_ordering {A B : ℂ → ℂ} (ha : BoundedAmplitude A)
    (hb : BoundedAmplitude B) (h : CompletelyMonotone (imaginaryDifference A B))
    {s : ℝ} (hs : 0 < s) : cost s (probability B) ≤ cost s (probability A) :=
  gaussian_ordering_of_diff ha hb h.toDifference hs

/-- Gaussian luminosity criterion with a second finite lead used as an upper
bound for the cost. No quadrature estimates are postulated by this theorem. -/
theorem gaussian_comparison {A B : ℂ → ℂ} (ha : BoundedAmplitude A)
    (hb : BoundedAmplitude B) (h : CompletelyMonotone (imaginaryDifference A B))
    {s R τ : ℝ} {D : ℝ → ℝ} (hs : 0 < s) (hR : 0 < R)
    (hcap : ∀ k > 0, probability B k/(4*R^2*k^2) ≤ D k)
    (hD : IntegrableOn (fun k => D k*weight k) (Ioi 0))
    (hgap : W s*τ/8 < threshold s R - cost s (probability A)) :
    1+τ/8 < luminosity D := by
  exact gaussian_uniform hs hR (fun k _ => (hb.probability_range k).1) hcap
    (hb.log_integrable hs) hD (hgap.trans_le
      (sub_le_sub_left (gaussian_ordering ha hb h hs) _))

end HawkingRadiation.Uniform
