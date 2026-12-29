import HawkingRadiation.ColdWallCheckerArithmetic

/-! # Signed enclosures and directed rounding -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

def Cover (B : Band) (x : ℝ) :=
  ∃ p n : ℝ, Encl B.1 p ∧ Encl B.2 n ∧ x = p-n

variable {b c : Box} {B C : Band} {m n : ℕ} {x y : ℝ}

lemma val_le (h : m ≤ n) : val m ≤ val n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma val_pos (h : 0 < m) : 0 < val m := by unfold val; positivity

lemma val_lt (h : m < n) : val m < val n :=
  div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

lemma micro (n : ℕ) : Encl (exactNat n) (val n) := by
  simpa only [exactNat,val,one_mul,Nat.cast_ofNat,show (10:ℝ)^6=1000000 by norm_num] using
    Encl.one.scale n (by decide : 0 < 1000000)

lemma unit_ratio (m : ℕ) (hn : 0 < n) :
    Encl (ratio unit m n) ((m:ℝ)/n) := by simpa using Encl.one.scale m hn

lemma single (m : ℕ) : Encl (singleton m) (Warm.val m) := ⟨le_rfl,le_rfl⟩

lemma test_le (hb : Encl b x) (hc : Encl c y) (h : le b c = true) : x ≤ y := by
  have he : b.2 ≤ c.1 := of_decide_eq_true h
  exact hb.2.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr he) S_pos.le).trans hc.1)

lemma sq_ok (hb : Encl b x) : Encl (sqB b) (x^2) := by simpa only [sq,sqB] using hb.mul hb

lemma min_ok (hb : Encl b x) (hc : Encl c y) : Encl (minB b c) (min x y) := by
  have he (m n : ℕ) : Warm.val (min m n) = min (Warm.val m) (Warm.val n) := by
    unfold Warm.val
    rw [Nat.cast_min,min_div_div_right S_pos.le]
  simp only [Encl,minB,he]
  exact ⟨min_le_min hb.1 hc.1, min_le_min hb.2 hc.2⟩

lemma positive_val (hm : 0 < m) : 0 < Warm.val m := by
  have := S_pos
  unfold Warm.val
  positivity

lemma clamp_sub (hb : Encl b x) (hc : Encl c y) : Encl (minus b c) (max (x-y) 0) := by
  have hl := val_sub_low (le_max_right (x-y) 0)
    ((sub_le_sub hb.1 hc.2).trans (le_max_left _ _))
  exact ⟨hl,max_le ((sub_le_sub hb.2 hc.1).trans (val_sub_le _ _)) (val_nonneg _)⟩

namespace Cover

lemma pos (hb : Encl b x) : Cover (positive b) x :=
  ⟨x,0,hb,Encl.zero,(sub_zero _).symm⟩

lemma diff (hb : Encl b x) (hc : Encl c y) : Cover (b,c) (x-y) :=
  ⟨x,y,hb,hc,rfl⟩

lemma add_ok (h : Cover B x) (h' : Cover C y) : Cover (add B C) (x+y) := by
  obtain ⟨p,n,hp,hn,rfl⟩ := h
  obtain ⟨q,m,hq,hm,rfl⟩ := h'
  exact ⟨_,_,hp.add hq,hn.add hm,by ring⟩

lemma neg_ok (h : Cover B x) : Cover (neg B) (-x) := by
  obtain ⟨p,n,hp,hn,rfl⟩ := h
  exact ⟨_,_,hn,hp,neg_sub p n⟩

lemma sub_ok (h : Cover B x) (h' : Cover C y) : Cover (sub B C) (x-y) :=
  h.add_ok h'.neg_ok

lemma scale_ok (h : Cover B x) (m : ℕ) (hn : 0 < n) :
    Cover (scale B m n) (x*m/n) := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  exact ⟨_,_,hp.scale m hn,hq.scale m hn,by ring⟩

lemma mul_ok (h : Cover B x) (h' : Cover C y) : Cover (mul B C) (x*y) := by
  obtain ⟨p,n,hp,hn,rfl⟩ := h
  obtain ⟨q,m,hq,hm,rfl⟩ := h'
  exact ⟨_,_,(hp.mul hq).add (hn.mul hm),(hp.mul hm).add (hn.mul hq),by ring⟩

lemma lower_ok (h : Cover B x) : Encl (lower B) (max x 0) := by
  obtain ⟨_,_,hp,hn,rfl⟩ := h
  exact clamp_sub hp hn

lemma clamp_ok (h : Cover B x) : Cover (clamp B) x := by
  refine ⟨_,_,h.lower_ok,h.neg_ok.lower_ok,?_⟩
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]; ring
  rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]

lemma strictly (h : Cover B x) (hp : 0 < (lower B).1) :
    0 < x ∧ Encl (lower B) x := by
  have hh := h.lower_ok
  have hu := (positive_val hp).trans_le hh.1
  have hx : 0 < x := by simpa using hu
  rw [max_eq_left hx.le] at hh
  exact ⟨hx,hh⟩

end Cover
end HawkingRadiation.Uniform.ColdWall.Checker
