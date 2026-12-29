import HawkingRadiation.PackRun
import HawkingRadiation.PackGenerate
import HawkingRadiation.PackPanel

/-! # Monotone propagation through charged radial intervals -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set WaveCert Transfer

namespace Charge

def direction (outward : Bool) (R S : ℚ) : Bool :=
  if outward then decide (R ≤ S) else decide (S ≤ R)

/-- Each pair specifies the final radius and the radial Taylor order.
The initial radius is passed along with the wave state. -/
def step (outward : Bool) (g : Charge) (f : Bin) (n : ℕ) (u : ℚ × ℕ)
    (a : ℚ × State) : Option (ℚ × State) :=
  let rate := g.rate f n a.1 u.1
  let rows := propose n u.2 rate a.2
  if direction outward a.1 u.1 &&
      g.check f a.1 u.1 && panel n rate a.2 rows then some (u.1,result n rows) else none

variable {u : ℚ × ℕ} {us : List (ℚ × ℕ)} {a b : State} {n : ℕ} {x t k : ℝ} {f : Bin}
    {g : Charge} {v : ℝ → ℝ} {R S : ℚ} {w : Vec} {outward : Bool}

theorem order (ha : step outward g f n u (R,a) = some (S,b)) :
    1 < (R:ℝ) ∧ 1 < (S:ℝ) ∧ if outward then (R:ℝ) ≤ S else (S:ℝ) ≤ R := by
  simp only [step] at ha
  split at ha
  next h =>
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj ha)
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨by exact_mod_cast h.1.2.1.1.1,by exact_mod_cast h.1.2.1.1.2,?_⟩
    cases outward <;> simpa [direction] using h.1.1
  contradiction

theorem correct (ha : step outward g f n u (R,a) = some (S,b))
    (hx : |x| ≤ 1) (hn : n ≤ 128) (hw : t*k = f.freq x)
    (hg : ∀ y ∈ Icc (0:ℝ) 1, g.Accurate (fun z => v (t*z)) (R+((S:ℝ)-R)*y))
    (hs : a.Valid n x w) (hb : N w ≤ 100000) :
    ∃ z, b.Valid n x z ∧ Panel v t k R ((S:ℝ)-R) w z stepError := by
  simp only [step] at ha
  split at ha
  next h =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha)
    have hr := Charge.charged_valid n hx h.1.2 hg
    rw [← hw] at hr
    simp only [Charge.check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact panel_ok hn hx (by exact_mod_cast h.1.2.1.1.1)
      (by rw [add_sub_cancel]; exact_mod_cast h.1.2.1.1.2) hr hs hb h.2
  contradiction

theorem ordered (h : run (step outward g f n) (R,a) us = some (S,b)) :
    if outward then (R:ℝ) ≤ S else (S:ℝ) ≤ R := by
  induction us generalizing R a with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    simp [h.1]
  | cons u us ih =>
    obtain ⟨⟨T,c⟩,hp,hq⟩ := run_cons h
    have hl := (order hp).2.2
    have hr := ih hq
    cases outward
    · exact le_trans (show (S:ℝ) ≤ T from hr) hl
    exact le_trans (show (R:ℝ) ≤ T from hl) hr

theorem close_bound {z : Vec} {ε : ℝ} (h : Close z w ε) (hz : N z ≤ 50000)
    (he : ε ≤ 1) : N w ≤ 100000 := by
  obtain ⟨c,hc,h⟩ := h
  have he' := N_sub (c • z) (c • z - w)
  rw [sub_sub_cancel,N_mul,hc,one_mul] at he'
  linarith

theorem cost_step (us : List (ℚ × ℕ)) (δ : ℝ) :
    (δ+stepError) + us.length*stepError = δ+((us.length+1:ℕ):ℝ)*stepError := by
  push_cast
  ring

variable {P Q : Solution v k (Ioi t)} {δ : ℝ}

theorem column (ha : run (step true g f n) (R,a) us = some (S,b))
    (hx : |x| ≤ 1) (hn : n ≤ 128) (hw : t*k = f.freq x) (ht : 0 < t)
    (hg : ∀ r : ℝ, 1 < r → r ≤ S → g.Accurate (fun z => v (t*z)) r)
    (hi : Incoming Q) (hs : a.Valid n x w) (hc : Close (col Q R) w δ)
    (he : δ + us.length*stepError ≤ 1) :
    ∃ z, b.Valid n x z ∧ Close (col Q S) z (δ+us.length*stepError) := by
  induction us generalizing R a w δ with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact ⟨_,hs,by simpa using hc⟩
  | cons u us ih =>
    obtain ⟨⟨T,c⟩,hp,hq⟩ := run_cons ha
    obtain ⟨hr,_,hRT⟩ := order hp
    change (R:ℝ) ≤ T at hRT
    have hTS : (T:ℝ) ≤ S := ordered hq
    have hb := close_bound hc ((N_col hi ht hr).trans (by norm_num)) (by
      refine le_trans (le_add_of_nonneg_right ?_) he
      unfold stepError
      positivity)
    have hg' (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
        g.Accurate (fun z => v (t*z)) (R+((T:ℝ)-R)*y) := by
      apply hg
      · exact hr.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hRT) hy.1))
      linarith only [hTS,mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hRT)]
    obtain ⟨z,hz,hp'⟩ := correct hp hx hn hw hg' hs hb
    have hc' := hp'.col_close ht (sub_nonneg.mpr hRT) hc
    rw [add_sub_cancel] at hc'
    rw [List.length_cons,← cost_step] at he ⊢
    exact ih hq hz hc' he

theorem inward (ha : run (step false g f n) (R,a) us = some (S,b))
    (hx : |x| ≤ 1) (hn : n ≤ 128) (hw : t*k = f.freq x) (ht : 0 < t)
    (hg : ∀ r : ℝ, 1 < r → S ≤ r → g.Accurate (fun z => v (t*z)) r)
    (hk : 0 < k) (hv : Speed v t) (ho : Outgoing P) (hu : t*k*R ≤ 100)
    (hs : a.Valid n x w) (hc : Close (row P R) w δ)
    (he : δ + us.length*stepError ≤ 1) :
    ∃ z, b.Valid n x z ∧ Close (row P S) z (δ+us.length*stepError) := by
  induction us generalizing R a w δ with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl⟩ := ha
    exact ⟨_,hs,by simpa using hc⟩
  | cons u us ih =>
    obtain ⟨⟨T,c⟩,hp,hq⟩ := run_cons ha
    obtain ⟨hr,ht',hRT⟩ := order hp
    change (T:ℝ) ≤ R at hRT
    have hTS : (S:ℝ) ≤ T := ordered hq
    have hT := (mul_le_mul_of_nonneg_left hRT (mul_pos ht hk).le).trans hu
    have hb := close_bound hc ((N_row hv ho ht hk hr).trans (by linarith)) (by
      refine le_trans (le_add_of_nonneg_right ?_) he
      unfold stepError
      positivity)
    have hg' (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
        g.Accurate (fun z => v (t*z)) (R+((T:ℝ)-R)*y) := by
      have h := mul_le_mul_of_nonpos_left hy.2 (sub_nonpos.mpr hRT)
      apply hg <;> linarith only [hTS,ht',h]
    obtain ⟨z,hz,hp'⟩ := correct hp hx hn hw hg' hs hb
    have hc' := hp'.row_close ht (sub_nonpos.mpr hRT) hc
    rw [add_sub_cancel] at hc'
    rw [List.length_cons,← cost_step] at he ⊢
    exact ih hq hT hz hc' he

end Charge

end HawkingRadiation.Pack
