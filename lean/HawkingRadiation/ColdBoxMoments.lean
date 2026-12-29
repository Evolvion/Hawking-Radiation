import HawkingRadiation.RetainedLoss
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Enclosing the Planck moments by a common finite power sum
A telescoping remainder controls each zeta tail. Only the integer
comparisons for the 40-term partial sums use kernel reduction.
-/
open Set Real Filter MeasureTheory
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox

def mom (j : ℕ) := ∫ k in Ioi 0, k^j * weight k

theorem mom0 : mom 0 = 1 := by simp [mom,weight_unit]

private def ζp (p : ℕ) := ∑' n : ℕ, 1/(n:ℝ)^(p+1)

private theorem eq_mom (j : ℕ) :
    mom j = 15 * ((j+3).factorial : ℝ) * ζp (j+3) / π^4 := by
  let f := fun k : ℝ => k^j * weight k
  have hc := integral_comp_mul_left_Ioi' f 0 (show 0 < 2*π by positivity)
  have he (a : ℝ) : 2*π * f (2*π*a) =
      (15*(2*π)^((j+3)+1)/π^4) * (a^(j+3)*Finite.occupation a) := by
    unfold f weight Spectrum.p Finite.occupation
    rw [mul_pow,pow_add,pow_add,pow_add]
    ring
  have hs := Real.summable_one_div_nat_pow.mpr (by omega : 1 < (j+3)+1)
  rw [mul_zero, smul_eq_mul] at hc
  change (∫ k in Ioi 0, f k) = _
  rw [← hc, ← integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul,Finite.planck_moment hs.hasSum]
  unfold ζp
  field_simp

private def acc (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc p n + 1000000000000/(n+1)^(p+1)

private lemma acc_ok (p n : ℕ) :
    let a := (acc p n : ℝ)
    let s := (∑ i ∈ Finset.range (n+1), 1/(i:ℝ)^(p+1))*1000000000000
    a ≤ s ∧ s ≤ a+n := by
  induction n with
  | zero => simp [acc]
  | succ n ih =>
    have hd : 0 < (n+1)^(p+1) := by positivity
    have hl := Nat.div_mul_le_self 1000000000000 ((n+1)^(p+1))
    have hu := Nat.lt_mul_div_succ 1000000000000 hd
    let M := (1000000000000/(n+1)^(p+1) : ℕ)
    have hl' : (M:ℝ) ≤ 1/((n:ℝ)+1)^(p+1)*1000000000000 := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      exact_mod_cast hl
    have hu' : 1/((n:ℝ)+1)^(p+1)*1000000000000 ≤ (M:ℝ)+1 := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast hu.le
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ _ (n+1),acc,Nat.cast_add,Nat.cast_add_one,add_mul]
    exact ⟨add_le_add ih.1 hl',by linarith only [add_le_add ih.2 hu']⟩

private lemma tail_step {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    1/(x+1)^(p+1) + 1/(x+1)^p ≤ 1/x^p := by
  rw [pow_succ]
  field_simp
  cases p with
  | zero => omega
  | succ p =>
    rw [pow_succ,pow_succ]
    have h := pow_le_pow_left₀ hx.le (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) p
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (x+1)^2 by positivity),
      show 0 ≤ x^p by positivity]

private lemma tail {p : ℕ} (hp : 0 < p) :
    (acc p 40:ℝ) / 1000000000000 ≤ ζp p ∧
    ζp p ≤ ((acc p 40:ℝ)+40) / 1000000000000 + 1/40^p := by
  let f := fun n : ℕ => 1/(n:ℝ)^(p+1)
  have hs : Summable f := Real.summable_one_div_nat_pow.mpr (by omega)
  have hh := acc_ok p 40
  dsimp only at hh
  refine ⟨le_trans ((div_le_iff₀ (by norm_num)).mpr hh.1)
    (hs.sum_le_tsum _ (fun n _ => by positivity)),?_⟩
  apply le_of_tendsto' (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 41))
  intro n
  dsimp only [Function.comp_apply]
  refine le_trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 1/((n:ℝ)+40)^p by positivity)) ?_
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add]
    norm_num only [Nat.cast_ofNat] at hh
    exact add_le_add_left ((le_div_iff₀ (by norm_num)).mpr hh.2) _
  | succ n ih =>
    rw [show n.succ + 41 = (n+41)+1 by omega,Finset.sum_range_succ,add_assoc]
    refine le_trans (add_le_add le_rfl ?_) ih
    convert tail_step hp (show 0 < (n:ℝ)+40 by positivity) using 1
    unfold f
    push_cast
    ring

private lemma bound {j l u : ℕ} {a b : ℝ}
    (hl : l ≤ acc (j+3) 40) (hu : acc (j+3) 40 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a*3.141592654^4 ≤ 15*((j+3).factorial:ℝ)*((l:ℝ)/1000000000000))
    (hy : 15*((j+3).factorial:ℝ)*(((u:ℝ)+40)/1000000000000+1/40^(j+3)) ≤ b*3.141592653^4) :
    mom j ∈ Icc a b := by
  have h := tail (show 0 < j+3 by omega)
  have hl' : (l:ℝ) ≤ acc (j+3) 40 := by exact_mod_cast hl
  have hu' : (acc (j+3) 40:ℝ) ≤ u := by exact_mod_cast hu
  have hπl : 3.141592653 ≤ π := (by norm_num : (3.141592653:ℝ) ≤ 3.14159265358979323846).trans
    pi_gt_d20.le
  have hπu : π ≤ 3.141592654 := pi_lt_d20.le.trans (by norm_num)
  rw [eq_mom,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · refine le_trans ?_ (hx.trans ?_)
    · gcongr
    · exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hl' (by norm_num)).trans h.1)
        (by positivity)
  · refine le_trans ?_ (hy.trans ?_)
    · refine mul_le_mul_of_nonneg_left (h.2.trans ?_) (by positivity)
      gcongr
    gcongr

theorem mom1 : mom 1 ∈ Icc 3.832229 3.832231 := by
  apply bound (l := 1036927662252) (u := 1036927662252)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom2 : mom 2 ∈ Icc 18.79924 18.79925 := by
  apply bound (l := 1017343060135) (u := 1017343060135)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom3 : mom 3 ∈ Icc 111.7983 111.7984 := by
  apply bound (l := 1008349277328) (u := 1008349277328)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom4 : mom 4 ∈ Icc 779.2727 779.2728 := by
  apply bound (l := 1004077356180) (u := 1004077356180)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom5 : mom 5 ∈ Icc 6221.335 6221.336 := by
  apply bound (l := 1002008392817) (u := 1002008392817)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom6 : mom 6 ∈ Icc 55935.37 55935.38 := by
  apply bound (l := 1000994575121) (u := 1000994575121)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom7 : mom 7 ∈ Icc 559074 559074.1 := by
  apply bound (l := 1000494188599) (u := 1000494188599)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom8 : mom 8 ∈ Icc 6148290 6148291 := by
  apply bound (l := 1000246086550) (u := 1000246086550)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom9 : mom 9 ∈ Icc 73770380 73770390 := by
  apply bound (l := 1000122713344) (u := 1000122713344)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

theorem mom10 : mom 10 ∈ Icc 958956000 958956100 := by
  apply bound (l := 1000061248132) (u := 1000061248132)
  all_goals first | decide +kernel | norm_num [Nat.factorial]

end HawkingRadiation.Uniform.ColdBox
