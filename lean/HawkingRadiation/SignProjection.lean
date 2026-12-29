import HawkingRadiation.TransitionBand

/-! # The phase-independent endpoint matching functional -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

/-- First variation of inverse modulus squared. -/
def projected (W Z : ℂ) : ℝ := -2 / ‖W‖^2 * (Z/W).re

theorem projected_eq (W Z : ℂ) : projected W Z = -2 * (conj W * Z).re / ‖W‖^4 := by
  rw [projected, Complex.div_re,Complex.normSq_eq_norm_sq,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem projected_add (W Z T : ℂ) :
    projected W (Z + T) = projected W Z + projected W T := by
  simp only [projected,add_div,Complex.add_re,mul_add]

theorem projected_sub (W Z T : ℂ) :
    projected W (Z - T) = projected W Z - projected W T := by
  simp only [projected,sub_div,Complex.sub_re,mul_sub]

theorem projected_rmul (W Z : ℂ) (a : ℝ) :
    projected W (a * Z) = a * projected W Z := by
  simp only [projected,mul_div_assoc,Complex.re_ofReal_mul]
  ring

theorem projected_phase {a : ℂ} (ha : ‖a‖ = 1) (W Z : ℂ) :
    projected (a*W) (a*Z) = projected W Z := by
  have hn := norm_pos_iff.mp (ha.symm ▸ zero_lt_one : 0 < ‖a‖)
  rw [projected,projected,norm_mul,ha,one_mul,mul_div_mul_left _ _ hn]

theorem projected_imag (W : ℂ) (a : ℝ) : projected W (Complex.I * a * W) = 0 := by
  rcases eq_or_ne W 0 with h|h
  · simp [projected,h]
  rw [projected,mul_div_cancel_right₀ _ h]
  simp

theorem projected_deriv {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (W : ℂ)
    (h : HasDerivAt f d x) :
    HasDerivAt (fun r => projected W (f r)) (projected W d) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h.div_const W)).const_mul _

theorem projected_bound (W Z : ℂ) : |projected W Z| ≤ 2 * ‖Z‖ / ‖W‖^3 := by
  rw [projected,abs_mul,abs_div,abs_of_nonneg (sq_nonneg ‖W‖),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans_eq ?_
  rw [norm_div]
  ring

private theorem inv_gap {a b d m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b)
    (hd : |a-b| ≤ d) : |1/a - 1/b| ≤ d/m^2 := by
  have ha' := hm.trans_le ha
  have hb' := hm.trans_le hb
  rw [div_sub_div _ _ ha'.ne' hb'.ne',one_mul,mul_one,abs_div,
    abs_of_pos (mul_pos ha' hb'),abs_sub_comm]
  have hh := (abs_nonneg _).trans hd
  rw [sq]
  gcongr

private theorem inv_sq_gap {W P : ℂ} {m : ℝ} (hm : 0 < m) (hw : m ≤ ‖W‖)
    (hp : m ≤ ‖P‖) : |1/‖W‖^2 - 1/‖P‖^2| ≤ 2*‖W-P‖ / m^3 := by
  have hd := inv_gap hm hw hp (abs_norm_sub_norm_le W P)
  have he : |1/‖W‖ + 1/‖P‖| ≤ 2/m := by
    rw [abs_of_nonneg (by positivity),show (2:ℝ)=1+1 by norm_num,add_div]
    exact add_le_add (one_div_le_one_div_of_le hm hw) (one_div_le_one_div_of_le hm hp)
  rw [show 1/‖W‖^2 - 1/‖P‖^2 = (1/‖W‖ + 1/‖P‖)*(1/‖W‖ - 1/‖P‖) by ring,abs_mul]
  refine (mul_le_mul he hd (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

private theorem inv_complex_gap {W P : ℂ} {m : ℝ} (hm : 0 < m) (hw : m ≤ ‖W‖)
    (hp : m ≤ ‖P‖) (G : ℂ) : |(G/W).re - (G/P).re| ≤ ‖G‖ * ‖W-P‖ / m^2 := by
  have hw' := norm_pos_iff.mp (hm.trans_le hw)
  have hp' := norm_pos_iff.mp (hm.trans_le hp)
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [div_sub_div _ _ hw' hp',mul_comm W G,← mul_sub,norm_div,norm_mul,norm_mul,norm_sub_rev]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by rw [sq]; gcongr)

theorem projected_gap_W {W P : ℂ} {m : ℝ} (hm : 0 < m) (hw : m ≤ ‖W‖)
    (hp : m ≤ ‖P‖) (G : ℂ) :
    |projected W G - projected P G| ≤ 6 * ‖W-P‖ * ‖G‖ / m^4 := by
  have hf : |(G/P).re| ≤ ‖G‖/m := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (by positivity) hm hp
  have he : |1/‖W‖^2| ≤ 1/m^2 := by
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  rw [show projected W G - projected P G =
    -2*((1/‖W‖^2)*((G/W).re - (G/P).re) + (1/‖W‖^2 - 1/‖P‖^2)*(G/P).re)
    by unfold projected; ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul he (inv_complex_gap hm hw hp G) (abs_nonneg _) (by positivity))
    (mul_le_mul (inv_sq_gap hm hw hp) hf (abs_nonneg _) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- Uniform replacement error on the real axis. The straight segment from
the trial product to the true product need not avoid zero. -/
theorem projected_gap {W P Z G : ℂ} {m ε δ B : ℝ} (hm : 0 < m) (hw : m ≤ ‖W‖)
    (hp : m ≤ ‖P‖) (he : ‖W-P‖ ≤ ε) (hd : ‖Z-G‖ ≤ δ) (hg : ‖G‖ ≤ B) :
    |projected W Z - projected P G| ≤ 2*δ/m^3 + 6*ε*B/m^4 := by
  refine (abs_sub_le (projected W Z) (projected W G) (projected P G)).trans (add_le_add ?_ ?_)
  · rw [← projected_sub]
    refine (projected_bound W _).trans ?_
    have hδ := (norm_nonneg _).trans hd
    gcongr
  refine (projected_gap_W hm hw hp G).trans ?_
  have hε := (norm_nonneg _).trans he
  gcongr

end HawkingRadiation.Response.Endpoint
