import HawkingRadiation.ColdWallCheckerPanel

/-! # Composition of verified slabs up to the selected cut -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

structure Valid (g : ℝ → ℝ) (a : ℝ) (l A K : ℕ) (s : State) : Prop where
  start : 0 < s.h₁
  radius : 0 < s.R
  variation : V g (val s.R) ≤ val s.v
  first : 0 < (lower s.X.1).1
  waves : ∃ u v z p, Chain g a (val l) (val A) (val K) (val s.h₁) (val s.R) u v z p ∧
    Column s.X u v ∧ Column s.Y z p

variable {g : ℝ → ℝ} {a : ℝ} {l A K : ℕ} {s w : State} {xs : List Slab}

lemma Floors.take (hf : Floors g a xs) (n : ℕ) : Floors g a (xs.take n) := by
  induction xs generalizing a n with
  | nil => simpa only [List.take_nil] using hf
  | cons x xs ih =>
    obtain ⟨R,h,v⟩ := x
    cases n with
    | zero => trivial
    | succ n => exact ⟨hf.1,hf.2.1,ih hf.2.2 n⟩

theorem proceed_ok (hk : 0 < K) (hv : Valid g a l A K s)
    (hf : Floors g (val s.R) xs) (he : proceed K s xs = some w) :
    Valid g a l A K w := by
  induction xs generalizing s with
  | nil =>
    rw [proceed,Option.some.injEq] at he
    exact he ▸ hv
  | cons x xs ih =>
    obtain ⟨R,h,v⟩ := x
    rw [proceed] at he
    split at he
    · rename_i hu
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hu
      have hh := panel_ok hk hu.1
      refine ih ?_ hf.2.2 he
      refine ⟨hv.start,Nat.zero_lt_of_lt hh.width,hf.2.1,hu.2,?_⟩
      obtain ⟨u,v,z,p,hc,hX,hY⟩ := hv.waves
      have hm := hh.advance_ok hX
      have hn := hh.advance_ok hY
      have hp := (hm.1.strictly hu.2).1
      exact ⟨_,_,_,_,hc.next (val_lt hh.width) (val_pos hh.positive) hf.1 hh.cap hp,hm,hn⟩
    contradiction

theorem run_ok (hk : 0 < K) (hf : Floors g a xs) (he : run l A K xs = some w) :
    Valid g a l A K w := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨R,h,v⟩ := x
    rw [run] at he
    split at he
    · rename_i hu
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hu
      have hh := panel_ok hk hu.1.1
      refine proceed_ok hk ?_ hf.2.2 he
      refine ⟨hh.positive,Nat.zero_lt_of_lt hh.width,hf.2.1,hu.2,?_⟩
      have hm := hh.advance_ok (show Column (positive unit,positive zero) 1 0 from
        ⟨Cover.pos Encl.one,Cover.pos Encl.zero⟩)
      have hp := (hm.1.strictly hu.2).1
      exact ⟨_,_,_,_,Chain.first (val_le hu.1.2) (val_lt hh.width)
        (val_pos hh.positive) hf.1 hh.cap hp,hm,hh.companion_ok⟩
    contradiction

theorem tBound_ok {u z : ℝ} (hv : Valid g a l A K s)
    (hu : Cover s.X.1 u) (hz : Cover s.Y.1 z) :
    1/val s.h₁ + max (val l*z/u) (val A*z/u) ≤ Warm.val (tBound l A s).2 ∧
    Encl (tBound l A s) (Warm.val (tBound l A s).2) := by
  let Z := mul s.Y.1 (positive (recip (lower s.X.1)))
  let f (r : ℕ) := lower (add (positive (ratio unit 1000000 s.h₁)) (scale Z r 1000000))
  have he := hz.mul_ok (Cover.pos ((hu.strictly hv.first).2.inv hv.first))
  have hh (r : ℕ) : 1/val s.h₁ + val r*z/u ≤ Warm.val (f r).2 := by
    have hc := (Cover.pos (unit_ratio 1000000 hv.start)).add_ok
      (he.scale_ok r (by decide : 0 < 1000000))
    refine le_trans ?_ hc.lower_ok.2
    refine le_trans ?_ (le_max_left _ _)
    unfold val
    push_cast
    exact le_of_eq (by ring)
  refine ⟨?_,single _⟩
  rw [← max_add_add_left]
  exact max_le ((hh l).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_left _ _)) S_pos.le)) ((hh A).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_right _ _)) S_pos.le))

end HawkingRadiation.Uniform.ColdWall.Checker
