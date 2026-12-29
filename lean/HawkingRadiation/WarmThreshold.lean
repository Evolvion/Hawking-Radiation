import HawkingRadiation.WarmReplay

/-! Fully rational lower endpoint for the Gaussian threshold. -/
namespace HawkingRadiation.Uniform.Warm
open Real

def upperH : ℕ → ℕ
  | 0 => 0
  | k+1 => upperH k + (S/(k+1)+1)

lemma harmonic_bound (k : ℕ) : (harmonic k:ℝ) ≤ val (upperH k) := by
  induction k with
  | zero => simp [upperH,val]
  | succ k ih =>
    rw [upperH,val_add,harmonic_succ,Rat.cast_add]
    refine add_le_add ih ?_
    have hh := div_le_div_of_nonneg_right (floor_upper S (Nat.succ_pos k)) S_pos.le
    rw [div_right_comm,div_self S_pos.ne',one_div] at hh
    simpa [val] using hh

lemma lower_log {x : ℝ} (hx : 0 < x) {u v : ℕ} (hv : 0 < v)
    (ht : 1 ≤ x * val (decay u v).1) : (u:ℝ)/v ≤ log x := by
  rw [le_log_iff_exp_le hx]
  have hh := ht.trans (mul_le_mul_of_nonneg_left (decay_ok (a := u) hv).1 hx.le)
  rwa [exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _)] at hh

set_option maxRecDepth 8000 in
private lemma upperH_2000 : upperH 2000 * 100000 ≤ 817837 * S := by decide +kernel

lemma euler_upper : eulerMascheroniConstant ≤ 0.5775 := by
  have hh := (harmonic_bound 2000).trans (show val (upperH 2000) ≤ 8.17837 by
    rw [val,div_le_iff₀ S_pos]
    have hx : (upperH 2000:ℝ)*100000 ≤ 817837*S := by exact_mod_cast upperH_2000
    linarith)
  have he : S ≤ 2000*(decay 76009 10000).1 := by decide +kernel
  have ht := lower_log (by norm_num : (0:ℝ) < 2000) (by norm_num : 0 < (10000:ℕ))
    (u := 76009) (by rw [val,← mul_div_assoc,le_div_iff₀ S_pos,one_mul]; exact_mod_cast he)
  have hu := eulerMascheroniConstant_lt_eulerMascheroniSeq' 2000
  rw [eulerMascheroniSeq',ite_eq_right (by decide)] at hu
  push_cast at ht hu
  linarith

lemma pi_hi : π ≤ 3.141593 := pi_lt_d20.le.trans (by norm_num)
lemma pi_lo : 3.141592 ≤ π := (by norm_num : (3.141592:ℝ) ≤ 3.14159265358979323846).trans
  pi_gt_d20.le

lemma W_lo : 6.646701 ≤ W 7.5 := by
  have hh : 1.7724536 ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
    ((by norm_num : (1.7724536:ℝ)^2 ≤ 3.141592).trans pi_lo)
  unfold W
  linarith

lemma cubic_lo : 1.60963 ≤ cubicMoment 7.5 := by
  have h₁ := pow_le_pow_left₀ (by norm_num) pi_lo 2
  have h₂ := pow_le_pow_left₀ pi_pos.le pi_hi 4
  have h₃ := pow_le_pow_left₀ (by norm_num) pi_lo 6
  have h₄ := pow_le_pow_left₀ pi_pos.le pi_hi 8
  norm_num [cubicMoment] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

lemma log_arg {y : ℝ} (hy : 0 < y) :
    151.5265/y^2 ≤ W 7.5/(4*(y/(4*π))^2*(π^4/15)) * 7.5 / 2 := by
  field_simp
  linarith [pow_le_pow_left₀ pi_pos.le pi_hi 2,W_lo]

lemma threshold_lo {y r : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hr : 0 ≤ r)
    (hl : r ≤ log (151.5265/y^2)) :
    6.646701*(r+0.21125-y/8) - 26.51537 ≤ threshold 7.5 (y/(4*π)) - W 7.5*y/8 := by
  have hh := hl.trans (log_le_log (by positivity) (log_arg hy))
  have hw := W_pos (by norm_num : (0:ℝ) < 7.5)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
  have hd : r+0.21125-y/8 ≤
      log (W 7.5/(4*(y/(4*π))^2*(π^4/15))) + log 7.5 -
      eulerMascheroniConstant/2 - log 2 + 1/2 - y/8 := by linarith [euler_upper]
  have hx := mul_le_mul W_lo hd (by linarith) hw.le
  unfold threshold
  linarith only [hx,cubic_lo]

end HawkingRadiation.Uniform.Warm
