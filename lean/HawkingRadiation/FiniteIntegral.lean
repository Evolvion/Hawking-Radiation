import HawkingRadiation.FiniteAbsolute
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Termwise integration in the inner quadratic Riccati coefficient. -/
noncomputable section
namespace HawkingRadiation.Finite

open MeasureTheory Set Filter
open scoped Topology

/-- Linear profile after rescaling v=τs and removing the factor -iw c₋. -/
def linearTerm (z : ℂ) (t : ℝ) (i : ℕ) :=
  Complex.exp (-((i:ℂ)+1)*t) / shifted z i

def linearProfile (z : ℂ) (t : ℝ) := ∑' i : ℕ, linearTerm z t i

private lemma linearTerm_summable {z : ℂ} (hz : z.re = 0) {t : ℝ} (ht : 0 < t) :
    Summable (fun i => ‖linearTerm z t i‖) := by
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hs.summable
  unfold linearTerm
  rw [norm_div, Complex.norm_exp, ← Real.exp_nat_mul]
  have hi := shifted_lb hz i
  have hh : 1 ≤ ‖shifted z i‖ := by linarith [(Nat.cast_nonneg (α := ℝ) i)]
  refine (div_le_self (Real.exp_pos _).le hh).trans (Real.exp_le_exp.mpr ?_)
  simp
  linarith

private def integrand (z : ℂ) (p : ℕ × ℕ) (t : ℝ) :=
  z * Complex.exp (-(shifted z (p.1+p.2+1))*t) / (shifted z p.1 * shifted z p.2)

private lemma expand_integrand {z : ℂ} (hz : z.re = 0) {t : ℝ} (ht : 0 < t) :
    z * Complex.exp (-z*t) * (linearProfile z t)^2 =
      ∑' p, integrand z p t := by
  have hs := linearTerm_summable hz ht
  unfold linearProfile
  rw [sq, tsum_mul_tsum_of_summable_norm hs hs, ← tsum_mul_left]
  apply tsum_congr
  intro p
  unfold linearTerm integrand
  rw [div_mul_div_comm, ← Complex.exp_add, ← mul_div_assoc, mul_assoc, ← Complex.exp_add]
  unfold shifted
  push_cast
  ring_nf

private lemma rate_neg {z : ℂ} (hz : z.re = 0) (i : ℕ) :
    (-shifted z i).re < 0 := by
  simp only [Complex.neg_re, neg_lt_zero, shifted, Complex.add_re, Complex.natCast_re,
    Complex.one_re, hz]
  positivity

private lemma integrand_integrable {z : ℂ} (hz : z.re = 0) (p : ℕ × ℕ) :
    IntegrableOn (integrand z p) (Ioi 0) := by
  exact ((integrableOn_exp_mul_complex_Ioi (rate_neg hz _) 0).const_mul z).div_const _

private lemma integral_integrand {z : ℂ} (hz : z.re = 0) (p : ℕ × ℕ) :
    (∫ t in Ioi 0, integrand z p t) = riccatiCell z p := by
  unfold integrand riccatiCell
  rw [integral_div, integral_const_mul, integral_exp_mul_complex_Ioi (rate_neg hz _)]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  ring


private lemma integral_norm_integrand {z : ℂ} (hz : z.re = 0) (p : ℕ × ℕ) :
    (∫ t in Ioi 0, ‖integrand z p t‖) =
     ‖z‖ * (1/((p.1:ℝ)+1+((p.2:ℝ)+1))) /
       (‖shifted z p.1‖ * ‖shifted z p.2‖) := by
  let r := (p.1:ℝ) + 1 + ((p.2:ℝ)+1)
  have he (t : ℝ) : ‖integrand z p t‖ =
      ‖z‖ * Real.exp (-r*t) / (‖shifted z p.1‖*‖shifted z p.2‖) := by
    unfold integrand
    rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
    congr 3
    simp [shifted, hz, r]
    left
    ring
  simp_rw [he]
  have hr : 0 < r := by unfold r; positivity
  rw [integral_div, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq]

private lemma terms_summable {z : ℂ} (hz : z.re = 0) :
    Summable (fun p => ∫ t in Ioi 0, ‖integrand z p t‖) := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun p => ?_) (riccati_majorant.mul_left ‖z‖)
  rw [integral_norm_integrand hz, ← mul_div_assoc, mul_one, div_div, mul_comm
    ((p.1:ℝ)+1+((p.2:ℝ)+1)), ← mul_div_assoc, mul_one]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (shifted_lb hz p.1) (shifted_lb hz p.2)
    (by positivity) (norm_nonneg _)) (by positivity)

/-- The quadratic integral at the limiting inner end equals its explicit
thermal coefficient. Both the infinite sum and the integral are evaluated
analytically with absolute summability. -/
theorem riccati_integral {a : ℝ} (ha : 0 < a) :
    let z := -((a:ℂ)*Complex.I)
    (∫ t in Ioi (0:ℝ), z * Complex.exp (-z*t) * (linearProfile z t)^2).re/2 =
      riccatiLimit a := by
  intro z
  have hz : z.re = 0 := by simp [z]
  have he : (∫ t in Ioi (0:ℝ), z * Complex.exp (-z*t) * (linearProfile z t)^2) =
      ∑' p, riccatiCell z p := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => expand_integrand hz ht)]
    rw [← integral_tsum_of_summable_integral_norm (integrand_integrable hz)
      (terms_summable hz)]
    exact tsum_congr (integral_integrand hz)
  rw [he]
  exact riccati_double_sum ha

end HawkingRadiation.Finite
