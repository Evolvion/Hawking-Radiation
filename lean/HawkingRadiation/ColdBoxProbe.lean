import HawkingRadiation.ColdBoxThreshold

/-! # Closed integer test for a collection of dips -/
namespace HawkingRadiation.Uniform.ColdBox
open Warm Real

def probe (s m n σ : ℕ) (ds : List Test) (q : ℤ) (t : ℕ) : Bool :=
  if 0 ≤ q then decide ((output s m n σ ds).2 * (decay t den).2 ≤ S*S)
  else decide (S*S ≤ (output s m n σ ds).1 * (decay t den).1)

def check (s m n : ℕ) (ds : List Test) : Poles → List ℕ → Bool
  | [], [] => true
  | (σ,q)::p,t::ts => probe s m n σ ds q t && check s m n ds p ts
  | _, _ => false

def test (s m n : ℕ) (ds : List Test) (ts : List ℕ) : Bool :=
  check s m n ds poles ts && decide (0 < budget s) && decide (0 ≤ value poles ts) &&
  decide (3141593*s*value poles ts < (budget s:ℤ)*1000000000000000000000000000)

variable {e : Exterior} {s m n σ t : ℕ} {ds : List Test} {ts : List ℕ} {q : ℤ}

private lemma probe_ok (hp' : Profile e m ds) (hs' : 0 < s) (hs : 0 < σ)
    (ht : probe s m n σ ds q t = true) :
    (q:ℝ) * (σ * log (amp m ds n (scaleS s*σ))) ≤ ((q*σ*t:ℤ):ℝ)/den := by
  have hd : 0 < (den:ℝ) := by norm_num [den]
  have hi := output_ok hp' hs' hs n
  have he := decay_ok (a := t) (b := den) (by decide)
  have hp := hp'.amp_pos n (mul_pos (show 0 < scaleS s by unfold scaleS; positivity) (show 0 < (σ:ℝ) by exact_mod_cast hs))
  have hh : ((q*σ*t:ℤ):ℝ)/den = (q:ℝ)*(σ*((t:ℝ)/den)) := by push_cast; ring
  rw [hh]
  unfold probe at ht
  split at ht
  · rename_i hq
    have hu : val (output s m n σ ds).2 * val (decay t den).2 ≤ 1 := by
      rw [val,val,div_mul_div_comm,div_le_one (mul_pos S_pos S_pos)]
      exact_mod_cast of_decide_eq_true ht
    have h := (mul_le_mul hi.2 he.2 he.nonneg (val_nonneg _)).trans hu
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _),← log_le_iff_le_exp hp] at h
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
      (by exact_mod_cast hq)
  · rename_i hq
    have hu : 1 ≤ val (output s m n σ ds).1 * val (decay t den).1 := by
      rw [val,val,div_mul_div_comm,one_le_div (mul_pos S_pos S_pos)]
      exact_mod_cast of_decide_eq_true ht
    have h := lower_log hp (v := den) (u := t) (by decide) (hu.trans
      (mul_le_mul_of_nonneg_right hi.1 (val_nonneg _)))
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left h (by positivity))
      (by exact_mod_cast (lt_of_not_ge hq).le)

private lemma check_ok (hp' : Profile e m ds) (hs' : 0 < s)
    {p : Poles} (hp : valid p) (ht : check s m n ds p ts = true) :
    linear (fun σ => σ*log (amp m ds n (scaleS s*σ))) p ≤ (value p ts:ℝ)/den := by
  induction p generalizing ts with
  | nil => cases ts <;> simp [linear,value]
  | cons p l ih =>
    obtain ⟨σ,q⟩ := p
    cases ts with
    | nil => simp [check] at ht
    | cons t ts =>
      simp only [check,Bool.and_eq_true] at ht
      have hh := probe_ok hp' hs' (show 0 < σ from hp _ List.mem_cons_self) ht.1
      rw [linear,value,Int.cast_add,add_div]
      exact add_le_add hh (ih (fun _ h => hp _ (List.mem_cons_of_mem _ h)) ht.2)


private lemma factor_out (a : ℝ) (f : ℝ → ℝ) (p : Poles) :
    linear (fun σ => a*σ*f σ) p = a*linear (fun σ => σ*f σ) p := by
  induction p with
  | nil => simp [linear]
  | cons p l ih =>
    rcases p with ⟨_,_⟩
    rw [linear,linear,ih]
    ring

private lemma scaled_budget {v : ℤ} (h : 3141593*s*v < (budget s:ℤ)*1000000000000000000000000000) :
    3.141593*(scaleS s*((v:ℝ)/den)/10^12) < read (budget s) := by
  have hh := Int.cast_lt (R := ℝ) |>.mpr h
  push_cast at hh
  norm_num [scaleS,den,read,scale]
  linarith only [hh]

theorem test_ok (hp : Profile e m ds) (hτ : e.τ ≤ 0.11) (ht : test s m n ds ts = true) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hs,hb⟩ := budget_bound hτ ht.1.1.2
  have hs' : 0 < s := by simpa [scaleS] using hs
  have hv := check_ok hp hs' poles_valid ht.1.1.1
  have hq : (0:ℝ) ≤ value poles ts := by exact_mod_cast ht.1.2
  have hf := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv hs.le) (by positivity : 0 ≤ (10:ℝ)^12)) pi_pos.le
  have hh := (hf.trans (mul_le_mul_of_nonneg_right pi_hi (by positivity))).trans_lt
    (scaled_budget ht.2)
  apply hp.signed n hs
  unfold charge
  rw [factor_out (scaleS s) (fun σ => log (amp m ds n (scaleS s*σ)))]
  exact lt_sub_comm.mp (hh.trans_le hb)

end HawkingRadiation.Uniform.ColdBox
