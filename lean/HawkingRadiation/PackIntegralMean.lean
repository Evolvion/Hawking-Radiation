import HawkingRadiation.PackCharged
import HawkingRadiation.WallCost

/-! # Integrating a packed polynomial over a symmetric interval

The lowest signed coefficient is recovered by centered division. Odd
powers integrate to zero. Rounding each even moment down in integer
arithmetic costs less than one unit before rescaling by the square of
the fixed-point denominator. -/

open Polynomial MeasureTheory
noncomputable section
namespace HawkingRadiation.Pack

variable {p : Un} {z : ℤ} {n b : ℕ}

theorem Fits.continuous (h : Fits p n b) : Continuous (fun x => atReal x p) := by
  induction n generalizing p with
  | zero => simp [h.empty,continuous_const]
  | succ n ih =>
    have hh := ih h.tail
    have he (x : ℝ) : atReal x p = x*atReal x p.divX + p.coeff 0 := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [map_add,map_mul,atReal_X,atReal_C]
    simp_rw [he]
    exact (continuous_id.mul hh).add continuous_const

namespace Mean

def upper (z : ℤ) := (z+(base:ℤ)/2)/base

/-- Traverse n signed digits, starting at exponent j. -/
def total (j : ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 =>
    let q := upper z
    let a := if j%2 = 0 then (z-base*q)/(j+1:ℕ) else 0
    a + total (j+1) q n

private theorem digit (h : Fits p (n+1) (2^310)) (he : atInt base p = z) :
    upper z = atInt base p.divX ∧ z-base*upper z = p.coeff 0 := by
  have hh : z = (base:ℤ)*atInt base p.divX + p.coeff 0 := by
    conv_lhs => rw [← he,← X_mul_divX_add p]
    rw [map_add,map_mul,atInt_X,atInt_C]
  have hv : (2*(2^310:ℤ)) < base := by decide +kernel
  have hp := abs_le.mp (h.cap 0)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hp
  have hb : (base:ℤ) ≠ 0 := by omega
  have hu : upper z = atInt base p.divX := by
    rw [upper,hh,add_assoc,Int.mul_add_ediv_left _ _ hb,
      Int.ediv_eq_zero_of_lt (by omega) (by omega),add_zero]
  exact ⟨hu, by rw [hu,hh,add_sub_cancel_left]⟩

private theorem int_div (a : ℤ) (j : ℕ) :
    |(a:ℝ)/(j+1:ℕ) - ((a/(j+1:ℕ):ℤ):ℝ)| ≤ 1 := by
  have hp : (0:ℤ) < (j+1:ℕ) := by positivity
  have he : (a:ℝ) = ((a/(j+1:ℕ):ℤ):ℝ)*(j+1:ℕ)+((a%(j+1:ℕ):ℤ):ℝ) := by
    exact_mod_cast (Int.ediv_mul_add_emod a ((j+1:ℕ):ℤ)).symm
  have hl : (0:ℝ) ≤ ((a%(j+1:ℕ):ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hp.ne'
  have hu : ((a%(j+1:ℕ):ℤ):ℝ) < (j+1:ℕ) := by exact_mod_cast Int.emod_lt_of_pos a hp
  have hd : (0:ℝ) < (j+1:ℕ) := by positivity
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  constructor <;> linarith

private theorem monomial (a : ℤ) (j : ℕ) :
    |(∫ x in (-1:ℝ)..1, (a:ℝ)*x^j)/2 -
      ((if j%2 = 0 then a/(j+1:ℕ) else 0 : ℤ):ℝ)| ≤ 1 := by
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,pow_succ]
  split
  next h =>
    rw [(Nat.even_iff.mpr h).neg_one_pow]
    convert int_div a j using 2
    push_cast
    ring
  next h =>
    rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)).neg_one_pow]
    norm_num


private theorem integral_step (h : Fits p (n+1) b) (j : ℕ) :
    (∫ x in (-1:ℝ)..1, x^j * atReal x p) =
      (∫ x in (-1:ℝ)..1, (p.coeff 0:ℝ)*x^j) +
      (∫ x in (-1:ℝ)..1, x^(j+1) * atReal x p.divX) := by
  have he (x : ℝ) : x^j * atReal x p = (p.coeff 0:ℝ)*x^j+x^(j+1)*atReal x p.divX := by
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,atReal_X,atReal_C]
    ring
  simp_rw [he]
  have hc := h.tail.continuous
  apply intervalIntegral.integral_add <;> apply Continuous.intervalIntegrable <;> fun_prop

theorem error (h : Fits p n (2^310)) (he : atInt base p = z) (j : ℕ) :
    |(∫ x in (-1:ℝ)..1, x^j * atReal x p)/2 - (total j z n:ℝ)| ≤ n := by
  induction n generalizing p z j with
  | zero => simp [h.empty,total]
  | succ n ih =>
    obtain ⟨hu,ha⟩ := digit h he
    rw [integral_step h j,add_div,total]
    rw [ha,Int.cast_add,add_sub_add_comm,Nat.cast_succ n,add_comm (n:ℝ)]
    exact (abs_add_le ..).trans (add_le_add (monomial _ _) (ih h.tail hu.symm _))

end Mean

/-- Average value on [-1,1] of the product of two fixed-point polynomials.
Only a single rational conversion is needed, after summing 192 moments. -/
def avg (z : ℤ) : ℚ := (Mean.total 0 z 384:ℚ)/(unit:ℚ)^2

theorem avg_error (hp : Fits p 384 (2^310)) (he : atInt base p = z) :
    |(∫ x in (-1:ℝ)..1, atReal x p/(unit:ℝ)^2)/2 - (avg z:ℝ)| ≤ 1/10^18 := by
  have hh := Mean.error hp he 0
  simp only [pow_zero,one_mul] at hh
  have hu := unit_pos
  rw [avg,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_natCast,
    intervalIntegral.integral_div,div_right_comm,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hu)]
  exact (div_le_div_of_nonneg_right hh (sq_nonneg _)).trans (by norm_num [unit])

end HawkingRadiation.Pack
