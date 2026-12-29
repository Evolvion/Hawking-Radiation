import HawkingRadiation.PackPlanckTaylor

/-! # Uniform exponential approximation in the frequency variable -/

open Real Set Finset
noncomputable section
namespace HawkingRadiation.Pack.Planck

def val (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::v => (a:ℝ)/unit + x*val x v

def digit (c d : ℚ) (j : ℕ) : ℤ :=
  (unit:ℤ) * (constant c * (-d).num^j) / ((fine * denominator (-d) j : ℕ) : ℤ)

def decay (c d : ℚ) : List ℤ := (List.range 96).map (digit c d)

variable {c d : ℚ} {x : ℝ}

theorem val_append (x : ℝ) (u v : List ℤ) :
    val x (u++v) = val x u + x^u.length * val x v := by
  induction u with
  | nil => simp [val]
  | cons a u ih =>
    rw [List.cons_append,val,ih,List.length_cons,val]
    ring

theorem val_range (x : ℝ) (u : ℕ → ℤ) (n : ℕ) :
    val x ((List.range n).map u) = ∑ j ∈ range n, (u j:ℝ)/unit * x^j := by
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [List.range_succ,List.map_append,val_append,List.length_map,List.length_range,
      ih,sum_range_succ,List.map_singleton,val,val]
    ring

theorem digit_bound (c d : ℚ) (j : ℕ) :
    |(digit c d j:ℝ)/unit - amp c * ((-(d:ℝ))^j / j.factorial)| ≤ 1/(unit:ℝ) := by
  have hf : 0 < fine := by decide +kernel
  have he := floor_scaled (constant c * (-d).num^j) (↑(fine*denominator (-d) j : ℕ))
    (by exact_mod_cast Nat.mul_pos hf (denominator_pos (-d) j)) unit (by decide +kernel)
  have heq : ((constant c * (-d).num^j:ℤ):ℝ) / ((↑(fine*denominator (-d) j : ℕ):ℤ):ℝ) =
      amp c * ((-(d:ℝ))^j / j.factorial) := by
    rw [← Rat.cast_neg,Rat.cast_def (-d),div_pow,denominator,amp]
    push_cast
    rw [div_div,div_mul_div_comm]
  rw [heq] at he
  exact he

theorem decay_rounding (c d : ℚ) (hx : |x| ≤ 1) :
    |val x (decay c d) - amp c * taylor (-(d:ℝ)*x) 96| ≤ 96/(unit:ℝ) := by
  rw [decay,val_range,taylor,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1/(unit:ℝ)) (fun j _ => ?_)).trans ?_
  · rw [show (digit c d j:ℝ)/unit*x^j - amp c*((-(d:ℝ)*x)^j / j.factorial) =
        ((digit c d j:ℝ)/unit - amp c*((-(d:ℝ))^j / j.factorial))*x^j by ring,
      abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans
      (digit_bound ..)
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

theorem decay_bound (h : valid c d) (hx : |x| ≤ 1) :
    |val x (decay c d) - exp (-arg c d x)| ≤ 1/10^31 := by
  let z := -(d:ℝ)*x
  have hz : |z| ≤ 12 := by
    rw [show z = -(d:ℝ)*x by rfl,abs_mul,abs_neg]
    exact (mul_le_mul (valid_spec h).2.2.1 hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu : |exp z| ≤ 3^12 := by
    rw [abs_of_pos (exp_pos _)]
    refine (exp_le_exp.mpr (show z ≤ (12:ℕ)*1 by push_cast; linarith only [(abs_le.mp hz).2])).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 12
  have ht : |amp c * taylor z 96 - exp (-arg c d x)| ≤ 2*(1/10^42)+2/10^42*3^12 := by
    rw [show -arg c d x = -(c:ℝ)+z by unfold z arg; ring,exp_add,
      show amp c * taylor z 96 - exp (-(c:ℝ))*exp z =
        (amp c - exp (-(c:ℝ)))*exp z - amp c*(exp z-taylor z 96) by ring,add_comm]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (amp_bound h) hu (abs_nonneg _) (by norm_num))
      (mul_le_mul (amp_abs h) (slope_bound hz) (abs_nonneg _) (by norm_num))
  exact (abs_sub_le _ (amp c*taylor z 96) _).trans
    ((add_le_add (decay_rounding c d hx) ht).trans (by norm_num [unit]))

end HawkingRadiation.Pack.Planck
