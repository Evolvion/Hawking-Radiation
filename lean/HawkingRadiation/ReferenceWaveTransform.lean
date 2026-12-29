import HawkingRadiation.ReferenceWaveOsc
import HawkingRadiation.HotLog

/-! # The oscillatory tail as a convergent exponential sum -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Osc
open HawkingRadiation.Finite HawkingRadiation.Uniform

def unit (v : ℝ) := 1/(exp v-1)
def pole (a : ℝ) : ℂ := -((a:ℂ)*Complex.I)
def wave (a v : ℝ) := Complex.exp (-pole a*v)
def tail (a v : ℝ) := ∫ u in Ioi v, (unit u:ℂ)*wave a u
def front (a v : ℝ) := ∫ u in (0:ℝ)..v, (unit u:ℂ)*(1-wave a u)

variable {a v : ℝ}

theorem pole_re (a : ℝ) : (pole a).re = 0 := by simp [pole]

theorem wave_abs (a v : ℝ) : ‖wave a v‖ = 1 := by
  simp [wave,Complex.norm_exp,pole_re]

theorem wave_eq (a v : ℝ) : wave a v = Complex.exp (Complex.I*↑(a*v)) := by
  rw [wave,pole,neg_neg]
  push_cast
  ring_nf

theorem wave_re (a v : ℝ) : (wave a v).re = cos (a*v) := by
  simp [wave_eq,Complex.exp_re]

theorem wave_mul (a v u : ℝ) : wave a v*wave a u = wave a (v+u) := by
  rw [wave,wave,wave,← Complex.exp_add,Complex.ofReal_add,mul_add]

theorem wave_shift (a : ℝ) (hv : 0 < v) : ‖1-wave a v‖ ≤ |a| *v := by
  rw [wave_eq,norm_sub_rev,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_of_pos hv]
  ring

theorem quadratic_pos (ha : 0 < a) : 0 < riccatiLimit a := by
  let f (n : ℕ) := ((shifted (pole a) n)⁻¹)^2
  have hs : Summable f := shifted_squares_summable (pole_re a)
  have he (n : ℕ) : ‖f n‖ < 1/((n:ℝ)+1)^2 := by
    rw [show f n = _ from rfl,norm_pow,norm_inv,inv_pow,← one_div,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,shifted,pole]
    simp
    rw [← one_div,← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos ha])
  have hz : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hu := Summable.tsum_lt_tsum (fun n => (he n).le) (he 0) hs.norm hz.summable
  rw [hz.tsum_eq] at hu
  have hv := ((Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hs.norm)).trans_lt hu
  rw [show (∑' n, f n).re = _ from shifted_sum_real ha] at hv
  unfold riccatiLimit
  simp only [div_eq_mul_inv,mul_inv] at hv ⊢
  linarith

theorem quadratic_integrable (ha : 0 < a) :
    IntegrableOn (fun v => pole a * wave a v * (linearProfile (pole a) v)^2) (Ioi 0) := by
  by_contra hn
  have hh : (∫ v in Ioi (0:ℝ), pole a*wave a v*(linearProfile (pole a) v)^2).re/2 =
      riccatiLimit a := riccati_integral ha
  rw [integral_undef hn,Complex.zero_re,zero_div] at hh
  exact (quadratic_pos ha).ne hh

private def mode (a : ℝ) (n : ℕ) (u : ℝ) := Complex.exp (-shifted (pole a) n * u)

private theorem mode_re (a : ℝ) (n : ℕ) : (-shifted (pole a) n).re = -((n:ℝ)+1) := by
  simp [shifted,pole_re]

theorem tail_series (a : ℝ) (hv : 0 < v) :
    tail a v = wave a v * linearProfile (pole a) v := by
  have hm (n : ℕ) : (-shifted (pole a) n).re < 0 := by rw [mode_re]; exact neg_neg_of_pos (by positivity)
  have hi (n : ℕ) : IntegrableOn (mode a n) (Ioi v) := integrableOn_exp_mul_complex_Ioi (hm n) v
  have hs (x : ℝ) (hx : 0 < x) := hasSum_geometric_of_lt_one (exp_pos (-x)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have he (x : ℝ) (j : ℕ) :
      exp (-((j:ℝ)+1)*x) = exp (-x)*exp (-x)^j := by
    rw [← exp_nat_mul,← exp_add]
    ring_nf
  have hu : Summable (fun n => ∫ u in Ioi v, ‖mode a n u‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      _ ((hs v hv).summable.mul_left (exp (-v)))
    intro n
    have hh (u : ℝ) : ‖mode a n u‖ = exp (-((n:ℝ)+1)*u) := by
      simp only [mode,Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
        mode_re,mul_zero,sub_zero]
    simp_rw [hh]
    have hn : 0 < (n:ℝ)+1 := by positivity
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hn),neg_div_neg_eq,he]
    exact div_le_self (by positivity) (by simp)
  have hx (x : ℝ) (hp : x ∈ Ioi (0:ℝ)) :
      (unit x:ℂ)*wave a x = ∑' n, mode a n x := by
    have hg (n : ℕ) : mode a n x = ↑(exp (-x)*exp (-x)^n)*wave a x := by
      rw [← he,mode,wave,Complex.ofReal_exp,← Complex.exp_add]
      unfold shifted
      push_cast
      ring_nf
    simp_rw [hg,tsum_mul_right,← Complex.ofReal_tsum,tsum_mul_left,(hs x hp).tsum_eq]
    have h₀ : 0 < x := hp
    have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr h₀)
    rw [unit,exp_neg]
    congr 2
    field_simp
  rw [tail,setIntegral_congr_fun measurableSet_Ioi (fun x (h : x ∈ Ioi v) => hx x (hv.trans h)),
    ← integral_tsum_of_summable_integral_norm hi hu,linearProfile,← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold mode
  rw [integral_exp_mul_complex_Ioi (hm n),neg_div_neg_eq,linearTerm,wave,← mul_div_assoc,
    ← Complex.exp_add]
  unfold shifted
  ring_nf

end HawkingRadiation.ReferenceWave.Osc
