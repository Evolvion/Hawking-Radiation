import HawkingRadiation.ColdBoxReplay

/-! # The finite choice of Gaussian widths and certified cost budgets -/

namespace HawkingRadiation.Uniform.ColdBox
open Warm Real

def budget : ℕ → ℕ
  | 80 => 32383382
  | 84 => 33527358
  | 88 => 34606087
  | 92 => 35618517
  | 96 => 36563670
  | _ => 0

private lemma threshold_bound {s τ l c b : ℝ} (hs : 0 < s) (hτ : τ ≤ 0.11)
    (hl : 0 ≤ l) (hu : l ≤ log (220.283*s^2)) (hc : c ≤ cubicMoment s)
    (hb : b ≤ 0.8862268*s*(l+0.21125-0.11/8)-s^2/2+c) :
    b ≤ threshold s 0.0088 - W s*τ/8 := by
  have hw := W_pos hs
  have hw' : 0.8862268*s ≤ W s := by
    have hh : 1.7724536 ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
      ((by norm_num : (1.7724536:ℝ)^2 ≤ 3.141592).trans pi_lo)
    unfold W
    linarith [mul_le_mul_of_nonneg_left hh hs.le]
  have ha : 220.283*s^2 ≤ W s/(4*0.0088^2*(π^4/15)) * s / 2 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le pi_hi 4) hs.le]
  have hh := hu.trans (log_le_log (by positivity) ha)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
  have hd : l+0.21125-0.11/8 ≤
      log (W s/(4*0.0088^2*(π^4/15))) + log s -
      eulerMascheroniConstant/2 - log 2 + 1/2 - τ/8 := by linarith [euler_upper]
  have hx := mul_le_mul hw' hd (by linarith) hw.le
  unfold threshold
  linarith only [hx,hc,hb]

private lemma endpoint {s τ c b : ℝ} {l : ℕ} (hs : 0 < s) (hτ : τ ≤ 0.11)
    (hl : S*1000 ≤ 220283*s^2*(decay l 10000000).1)
    (hc : c ≤ 3.141592^2/6 - 2*(3.141593^4/90)/s^2 +
      12*(3.141592^6/945)/s^4 - 120*(3.141593^8/9450)/s^6)
    (hb : b ≤ 0.8862268*s*(l/10000000+0.21125-0.11/8)-s^2/2+c) :
    b ≤ threshold s 0.0088 - W s*τ/8 := by
  refine threshold_bound (l := (l:ℝ)/10000000) hs hτ (by positivity) ?_ ?_ hb
  · have hh := lower_log (show 0 < 220.283*s^2 by positivity)
      (by decide : 0 < (10000000:ℕ)) (u := l) (by
        rw [val,← mul_div_assoc,one_le_div S_pos]
        linarith only [hl])
    simpa using hh
  · refine hc.trans ?_
    have hp : (0:ℝ) ≤ 3.141592 := by norm_num
    unfold cubicMoment
    gcongr <;> first | exact pi_hi | exact pi_lo

theorem budget_bound {s : ℕ} {τ : ℝ} (hτ : τ ≤ 0.11) (hb : 0 < budget s) :
    0 < scaleS s ∧ read (budget s) ≤ threshold (7.5*scaleS s) 0.0088 -
      W (7.5*scaleS s)*τ/8 := by
  have hs : s = 80 ∨ s = 84 ∨ s = 88 ∨ s = 92 ∨ s = 96 := by
    unfold budget at hb
    split at hb <;> omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · refine ⟨by norm_num [scaleS],endpoint (l := 89784320) (c := 1591641/1000000)
      (by norm_num [scaleS]) hτ ?_ (by norm_num [scaleS]) (by norm_num [read,budget,scaleS,scale])⟩
    have hh : S*100000 ≤ 793018800*(decay 89784320 10000000).1 :=
      by decide +kernel
    have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hh'
    norm_num [scaleS]
    linarith only [hh']
  · refine ⟨by norm_num [scaleS],endpoint (l := 90760123) (c := 1596217/1000000)
      (by norm_num [scaleS]) hτ ?_ (by norm_num [scaleS]) (by norm_num [read,budget,scaleS,scale])⟩
    have hh : S*100000 ≤ 874303227*(decay 90760123 10000000).1 :=
      by decide +kernel
    have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hh'
    norm_num [scaleS]
    linarith only [hh']
  · refine ⟨by norm_num [scaleS],endpoint (l := 91690523) (c := 1600216/1000000)
      (by norm_num [scaleS]) hτ ?_ (by norm_num [scaleS]) (by norm_num [read,budget,scaleS,scale])⟩
    have hh : S*100000 ≤ 959552748*(decay 91690523 10000000).1 :=
      by decide +kernel
    have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hh'
    norm_num [scaleS]
    linarith only [hh']
  · refine ⟨by norm_num [scaleS],endpoint (l := 92579559) (c := 1603736/1000000)
      (by norm_num [scaleS]) hτ ?_ (by norm_num [scaleS]) (by norm_num [read,budget,scaleS,scale])⟩
    have hh : S*100000 ≤ 1048767363*(decay 92579559 10000000).1 :=
      by decide +kernel
    have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hh'
    norm_num [scaleS]
    linarith only [hh']
  · refine ⟨by norm_num [scaleS],endpoint (l := 93430751) (c := 1606854/1000000)
      (by norm_num [scaleS]) hτ ?_ (by norm_num [scaleS]) (by norm_num [read,budget,scaleS,scale])⟩
    have hh : S*100000 ≤ 1141947072*(decay 93430751 10000000).1 :=
      by decide +kernel
    have hh' := Nat.cast_le (α := ℝ) |>.mpr hh
    push_cast at hh'
    norm_num [scaleS]
    linarith only [hh']

end HawkingRadiation.Uniform.ColdBox
