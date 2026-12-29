import HawkingRadiation.WarmThreshold

/-! Integer certificate for a single closed temperature interval. -/
namespace HawkingRadiation.Uniform.Warm
open Real Set

def den : ℕ := 10000000000000

def probe (a n s : ℕ) (q : ℤ) (t : ℕ) : Bool :=
  if 0 ≤ q then decide ((output a n s).2 * (decay t den).2 ≤ S*S)
  else decide (S*S ≤ (output a n s).1 * (decay t den).1)

def check (a n : ℕ) : Poles → List ℕ → Bool
  | [], [] => true
  | (s,q)::p,t::ts => probe a n s q t && check a n p ts
  | _, _ => false

def value : Poles → List ℕ → ℤ
  | (s,q)::p,t::ts => q*s*t + value p ts
  | _,_ => 0

def testAt (p : Poles) (a n b c : ℕ) (t : List ℕ) : Bool :=
  check a n p t &&
  decide (b^2*S ≤ 15152650000000000*(decay c den).1) &&
  decide (0 ≤ value p t) &&
  decide (3141593*value p t + 265153700000000000000000000000000 <
    6646701000000000000*((c:ℤ)+2112500000000-125000*b))

def test := testAt poles

variable {a b n s c t : ℕ} {q : ℤ} {ts : List ℕ}

private lemma probe_ok (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : 2 ≤ n) (hs : 0 < s)
    (ht : probe a n s q t = true) :
    (q:ℝ) * (s * log (amp a n s)) ≤ ((q*s*t:ℤ):ℝ)/den := by
  have hd : 0 < (den:ℝ) := by norm_num [den]
  have hi := output_ok ha hn hs
  have he := decay_ok (a := t) (b := den) (by decide)
  have hp := amp_pos ha hn (show 0 < (s:ℝ) by exact_mod_cast hs)
  have hh : ((q*s*t:ℤ):ℝ)/den = (q:ℝ)*(s*((t:ℝ)/den)) := by push_cast; ring
  rw [hh]
  unfold probe at ht
  split at ht
  · rename_i hq
    have hu : val (output a n s).2 * val (decay t den).2 ≤ 1 := by
      rw [val,val,div_mul_div_comm,div_le_one (mul_pos S_pos S_pos)]
      exact_mod_cast of_decide_eq_true ht
    have h := (mul_le_mul hi.2 he.2 he.nonneg (val_nonneg _)).trans hu
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp hp] at h
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
      (by exact_mod_cast hq)
  · rename_i hq
    have hu : 1 ≤ val (output a n s).1 * val (decay t den).1 := by
      rw [val,val,div_mul_div_comm,one_le_div (mul_pos S_pos S_pos)]
      exact_mod_cast of_decide_eq_true ht
    have h := lower_log hp (v := den) (u := t) (by decide) (hu.trans
      (mul_le_mul_of_nonneg_right hi.1 (val_nonneg _)))
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left h (by positivity))
      (by exact_mod_cast (lt_of_not_ge hq).le)

private lemma check_ok (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : 2 ≤ n)
    {p : Poles} (hp : valid p) (ht : check a n p ts = true) :
    linear (fun σ => σ*log (amp a n σ)) p ≤ (value p ts:ℝ)/den := by
  induction p generalizing ts with
  | nil => cases ts <;> simp [linear,value]
  | cons p l ih =>
    obtain ⟨s,q⟩ := p
    cases ts with
    | nil => simp [check] at ht
    | cons t ts =>
      simp only [check,Bool.and_eq_true] at ht
      have hh := probe_ok ha hn (show 0 < s from hp _ List.mem_cons_self) ht.1
      rw [linear,value,Int.cast_add,add_div]
      exact add_le_add hh (ih (fun _ h => hp _ (List.mem_cons_of_mem _ h)) ht.2)

private lemma log_check (hb : 0 < b) (ht : b^2*S ≤ 15152650000000000*(decay c den).1) :
    (c:ℝ)/den ≤ log (151.5265/(temp b)^2) := by
  apply lower_log (by unfold temp; positivity) (by decide : 0 < den)
  have hx : (b:ℝ)^2*S ≤ 15152650000000000*(decay c den).1 := by exact_mod_cast ht
  have := S_pos
  unfold temp val
  field_simp
  linarith

private lemma endpoint_score {b c : ℕ} {u : ℝ} (hs : 3141593*u + 265153700000000000000000000000000 <
      6646701000000000000*((c:ℝ)+2112500000000-125000*b)) :
    3.141593*(u/den/10^12) < 6.646701*((c:ℝ)/den+0.21125-temp b/8) - 26.51537 := by
  unfold den temp
  push_cast
  linarith

lemma testAt_ok {e : Exterior} {p : Poles} (hp : valid p) (ha : 0 < a) (hn : 2 ≤ n) (hb : b ≤ 10000000)
    (ht : testAt p a n b c ts = true) (hτ : e.τ ∈ Icc (temp a) (temp b)) :
    W 7.5*temp b/8 < threshold 7.5 (temp b/(4*π)) -
      π * (linear (fun σ => σ*log (amp a n σ)) p / 10^12) := by
  simp only [testAt,Bool.and_eq_true,decide_eq_true_eq] at ht
  have ha' : temp a ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold temp; positivity,hτ.1.trans e.temperature.2⟩
  have hb' : 0 < temp b := e.temperature.1.trans_le hτ.2
  have hb'' : temp b ≤ 1 := by
    unfold temp
    rw [div_le_one (by norm_num)]
    exact_mod_cast hb
  have hh := threshold_lo hb' hb'' (by positivity)
    (log_check (by simpa [temp] using hb') ht.1.1.2)
  have hu := check_ok ha' hn hp ht.1.1.1
  have hp : (0:ℝ) ≤ value p ts := by exact_mod_cast ht.1.2
  have hk := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (10:ℝ)^12)) pi_pos.le
  have hj := hk.trans (mul_le_mul_of_nonneg_right pi_hi (by positivity))
  have hs : (3141593:ℝ)*value p ts + 265153700000000000000000000000000 <
      6646701000000000000*((c:ℝ)+2112500000000-125000*b) := by
    have hh := Int.cast_lt (R := ℝ) |>.mpr ht.2
    push_cast at hh
    exact hh
  exact (lt_sub_comm.mp ((hj.trans_lt (endpoint_score hs)).trans_le hh))

theorem test_ok {e : Exterior} (ha : 0 < a) (hn : 2 ≤ n) (hb : b ≤ 10000000)
    (ht : test a n b c ts = true) (hτ : e.τ ∈ Icc (temp a) (temp b)) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) :=
  signed_mesh ha hn hτ (testAt_ok poles_valid ha hn hb ht hτ)

end HawkingRadiation.Uniform.Warm
