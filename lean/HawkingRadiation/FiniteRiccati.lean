import HawkingRadiation.FiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Tactic.LinearCombination

/-! Exact evaluation of the quadratic Riccati sum. -/
noncomputable section
namespace HawkingRadiation.Finite
open Filter Complex
open UpperHalfPlane hiding I
open scoped Topology Real


private theorem cotDerivative {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (∑' n : ℤ, 1/(z+n)^2) = (π:ℂ)^2 / (sin (π*z))^2 := by
  have hp : sin (π*z) ≠ 0 := sin_pi_mul_ne_zero (coe_mem_integerComplement ⟨z, hz⟩)
  have he := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hz
  rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_upperHalfPlaneSet hz] at he
  have ht : HasDerivAt (fun x : ℂ => π*x) (π:ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (π:ℂ)
  have hc := (Complex.hasDerivAt_cos (π*z)).comp z ht
  have hs := (Complex.hasDerivAt_sin (π*z)).comp z ht
  have hq := (hc.div hs hp).const_mul (π:ℂ)
  simp only [cot_eq_cos_div_sin] at he
  change deriv (fun x : ℂ => (π:ℂ)*(cos (π*x)/sin (π*x))) z = _ at he
  erw [hq.deriv] at he
  norm_num at he
  have ha := sin_sq_add_cos_sq (π*z)
  simp only [one_div]
  rw [← neg_inj, ← he]
  field_simp [hp]
  linear_combination -ha

private lemma upper_ia {a : ℝ} (ha : 0 < a) : (a:ℂ)*I ∈ upperHalfPlaneSet := by
  change 0 < ((a:ℂ)*I).im
  simpa using ha

private lemma ia_sum {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, 1/((a:ℂ)*I+n)^2) = (↑(-(π^2)/(Real.sinh (π*a))^2) : ℂ) := by
  rw [cotDerivative (upper_ia ha), ← mul_assoc, sin_mul_I, mul_pow, I_sq]
  push_cast
  ring

private lemma pairSum (a : ℝ) :
    (∑' n : ℤ, 1/((a:ℂ)*I+n)^2).re =
    2*(∑' n : ℕ, ((shifted (-(a*I)) n)⁻¹)^2).re - 1/a^2 := by
  let f := fun n : ℤ => 1/((a:ℂ)*I+n)^2
  have hp : (fun n : ℕ => f (n+1)) =
      (fun n : ℕ => ((shifted (a*I) n)⁻¹)^2) := by
    ext1 n
    unfold shifted f
    push_cast
    rw [add_comm, inv_pow, one_div]
  have hn : (fun n : ℕ => f (-(n+1))) =
      (fun n : ℕ => ((shifted (-(a*I)) n)⁻¹)^2) := by
    ext1 n
    unfold shifted f
    push_cast
    rw [inv_pow, one_div]
    congr 1
    ring
  have hs : Summable (fun n : ℕ => f (n+1)) := hp.symm ▸
    shifted_squares_summable (z := a*I) (by simp)
  have ht : Summable (fun n : ℕ => f (-(n+1))) := hn.symm ▸
    shifted_squares_summable (z := -(a*I)) (by simp)
  have hc : (∑' n : ℕ, ((shifted (a*I) n)⁻¹)^2).re =
      (∑' n : ℕ, ((shifted (-(a*I)) n)⁻¹)^2).re := by
    rw [← Complex.conj_re, conj_tsum]
    simp [shifted]
  have h₀ : f 0 = (↑(-(1:ℝ)/a^2) : ℂ) := by
    unfold f
    rw [Int.cast_zero, add_zero, mul_pow, I_sq]
    push_cast
    ring
  change (∑' n, f n).re = _
  rw [tsum_of_add_one_of_neg_add_one hs ht, hp, hn, h₀, add_re, add_re, hc, ofReal_re]
  ring

/-- Hyperbolic partial fraction identity used at the inner end. -/
theorem shifted_sum_real {a : ℝ} (ha : 0 < a) :
    (∑' n, ((shifted (-(a*I)) n)⁻¹)^2).re =
       1/(2*a^2) - π^2/(2*(Real.sinh (π*a))^2) := by
  have he := pairSum a
  rw [ia_sum ha, ofReal_re] at he
  linear_combination -he/2

def riccatiLimit (a : ℝ) :=
  π^2/12 - 1/(4*a^2) + π^2/(4*(Real.sinh (π*a))^2)

/-- The inner quadratic term in the Riccati expansion, with the factor 1/2. -/
theorem riccati_inner {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N => (riccatiSum (-(a*I)) N).re/2) atTop (𝓝 (riccatiLimit a)) := by
  have ht := (Complex.continuous_re.tendsto _).comp
    (tendsto_riccatiSum (z := -(a*I)) (by simp))
  have hs : (((π:ℂ)^2/6 - ∑' n, ((shifted (-(a*I)) n)⁻¹)^2).re)/2 =
      riccatiLimit a := by
    rw [sub_re, shifted_sum_real ha, show ((π:ℂ)^2/6) = ↑(π^2/6:ℝ) by push_cast; rfl,
        ofReal_re]
    unfold riccatiLimit
    ring
  exact hs ▸ ht.div_const 2

/-- The outer coefficient furnished by the large-a limit. -/
theorem riccati_outer : Tendsto riccatiLimit atTop (𝓝 (π^2/12)) := by
  have ht : Tendsto (fun x : ℝ => Real.sinh (π*x)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (by positivity : 0 < π/2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp
    rw [Real.sinh_eq]
    have hn := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hx))
    linarith [Real.add_one_le_exp (π*x)]
  have hu := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide))
  have hv := (hu.const_mul_atTop (by norm_num : (0:ℝ) < 4)).const_div_atTop 1
  have hw := ((hu.comp ht).const_mul_atTop (by norm_num : (0:ℝ) < 4)).const_div_atTop (π^2)
  unfold riccatiLimit
  simpa only [sub_zero, add_zero, Function.comp_def] using
    ((tendsto_const_nhds (x := π^2/12)).sub hv).add hw

end HawkingRadiation.Finite
