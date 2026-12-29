import HawkingRadiation.PackPlanckBase

/-! # Two rational Taylor bounds for the decaying exponential

The constant at the bin centre uses 256 terms, with a single rounding
at the end. On the normalized interval the exponential in x needs only
96 terms. Both errors use an absolute tail bound. -/

open Real Set Finset
noncomputable section
namespace HawkingRadiation.Pack.Planck

def taylor (z : ℝ) (n : ℕ) := ∑ j ∈ range n, z^j / (j.factorial:ℝ)

private theorem taylor_bound {z : ℝ} {n : ℕ} (h : |z|/n.succ ≤ 1/2) :
    |exp z - taylor z n| ≤ |z|^n/n.factorial * 2 := by
  have hc : ‖(z:ℂ)‖ / (n.succ:ℝ) ≤ 1/2 := by exact_mod_cast h
  unfold taylor
  exact_mod_cast Complex.exp_bound' hc

private theorem taylor_small {z : ℝ} {n m : ℕ} (h : |z| ≤ m)
    (hu : 2*m ≤ n+1) (ht : 2*m^n * 10^42 ≤ n.factorial) :
    |exp z - taylor z n| ≤ 1/10^42 := by
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hc : |z|/n.succ ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith only [h,show 2*(m:ℝ) ≤ n+1 by exact_mod_cast hu]
  refine (taylor_bound hc).trans ?_
  have hi : 2*(m:ℝ)^n * 10^42 ≤ n.factorial := by exact_mod_cast ht
  have hp := pow_le_pow_left₀ (abs_nonneg z) h n
  field_simp
  linarith only [hi,hp]

theorem center_bound {z : ℝ} (h : |z| ≤ 64) :
    |exp z - taylor z 256| ≤ 1/10^42 :=
  taylor_small (m := 64) (by exact_mod_cast h) (by decide) (by decide +kernel)

theorem slope_bound {z : ℝ} (h : |z| ≤ 12) :
    |exp z - taylor z 96| ≤ 1/10^42 :=
  taylor_small (m := 12) (by exact_mod_cast h) (by decide) (by decide +kernel)

/-- Clearing all denominators avoids reductions of intermediate fractions. -/
def numerator (z : ℚ) : ℕ → ℤ
  | 0 => 1
  | n+1 => z.den*(n+1:ℤ)*numerator z n + z.num^(n+1)

def denominator (z : ℚ) (n : ℕ) : ℕ := z.den^n * n.factorial

theorem denominator_pos (z : ℚ) (n : ℕ) : 0 < denominator z n :=
  Nat.mul_pos (Nat.pow_pos z.den_pos) n.factorial_pos

theorem numerator_eq (z : ℚ) (n : ℕ) :
    (numerator z n:ℝ) / denominator z n = taylor z (n+1) := by
  induction n with
  | zero => norm_num [numerator,denominator,taylor]
  | succ n ih =>
    rw [taylor,sum_range_succ,← taylor,← ih,numerator,denominator,denominator,
      Nat.factorial_succ]
    push_cast
    rw [Rat.cast_def z, div_pow]
    have hz : (0:ℝ) < z.den := by exact_mod_cast z.den_pos
    have hn : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    field_simp
    ring

theorem floor_quotient (i j : ℤ) (hj : 0 < j) : |((i/j:ℤ):ℝ) - (i:ℝ)/j| ≤ 1 := by
  have h₀ : (0:ℝ) < j := by exact_mod_cast hj
  have hl : (0:ℝ) ≤ ((i%j:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg i hj.ne'
  have hu : ((i%j:ℤ):ℝ) < j := by exact_mod_cast Int.emod_lt_of_pos i hj
  have he : ((i%j:ℤ):ℝ) + (j:ℝ)*((i/j:ℤ):ℝ) = (i:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv i j
  rw [abs_sub_comm,div_sub' h₀.ne',abs_div,abs_of_pos h₀,div_le_one h₀,
    ← he,add_sub_cancel_right,abs_of_nonneg hl]
  exact hu.le

theorem floor_scaled (i j : ℤ) (hj : 0 < j) (s : ℕ) (hs : 0 < s) :
    |(((s:ℤ)*i/j:ℤ):ℝ)/(s:ℝ) - (i:ℝ)/j| ≤ 1/(s:ℝ) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [div_sub' hs'.ne',abs_div,abs_of_pos hs',← mul_div_assoc]
  have h := floor_quotient ((s:ℤ)*i) j hj
  rw [Int.cast_mul,Int.cast_natCast] at h
  exact div_le_div_of_nonneg_right h hs'.le

def fine : ℕ := 2^160

def constant (c : ℚ) : ℤ :=
  (fine:ℤ) * numerator (-c) 255 / denominator (-c) 255

def amp (c : ℚ) : ℝ := (constant c:ℝ)/fine

theorem amp_bound {c d : ℚ} (h : valid c d) :
    |amp c - exp (-(c:ℝ))| ≤ 2/10^42 := by
  have hv := valid_spec h
  have hc := center_bound (z := -(c:ℝ)) (by rw [abs_neg,abs_of_nonneg hv.1]; exact hv.2.1)
  have he := floor_scaled (numerator (-c) 255) (denominator (-c) 255)
    (by exact_mod_cast denominator_pos (-c) 255) fine (by decide +kernel)
  rw [Int.cast_natCast,numerator_eq,Rat.cast_neg] at he
  refine (abs_sub_le _ (taylor (-(c:ℝ)) 256) _).trans ?_
  rw [abs_sub_comm (taylor _ _)]
  exact (add_le_add he hc).trans (by norm_num [fine])

theorem amp_abs {c d : ℚ} (h : valid c d) : |amp c| ≤ 2 := by
  have he := (abs_sub_abs_le_abs_sub _ _).trans (amp_bound h)
  rw [abs_of_pos (exp_pos _)] at he
  linarith only [he,exp_le_one_iff.mpr (neg_nonpos.mpr (valid_spec h).1)]

end HawkingRadiation.Pack.Planck
