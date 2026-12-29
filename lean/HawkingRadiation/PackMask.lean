import HawkingRadiation.PackGrid

/-! # Checking every coefficient of a polynomial in one reduction -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

variable {w n m l a b : ℕ}

theorem mask_exists (hw : 0 < w) (hb : 2*b ≤ radix w) (n v : ℕ) :
    ∃ p : Un, Fits p n b ∧ atInt (radix w) p =
      (↑(v &&& ((2*b-1)*ones (radix w) n)) : ℤ) - ↑(b*ones (radix w) n) := by
  induction n generalizing v with
  | zero => exact ⟨0,Fits.zero 0 b,by simp⟩
  | succ n ih =>
    let B := radix w
    have hg : 1 < B := radix_gt hw
    have ht : 2*b-1 < radix w := by unfold B at hg; omega
    obtain ⟨p,hp,he⟩ := ih (v / B)
    let d := (v % B &&& (2*b-1))
    have hd : d ≤ 2*b-1 := Nat.and_le_right
    have hc : |(d:ℤ)-b| ≤ b := by rw [abs_le]; omega
    refine ⟨X*p+C ((d:ℤ)-b),hp.cons hc,?_⟩
    rw [splice hw _ v ht,ones_succ (radix_gt hw),map_add,map_mul,
      atInt_X,atInt_C,he]
    change (B : ℤ) * (↑(v / B &&& ((2*b-1)*ones B n)) - ↑(b*ones B n)) +
      (↑d - ↑b) = ↑(d + B*(v / B &&& ((2*b-1)*ones B n))) - ↑(b*(1+B*ones B n))
    push_cast
    ring

theorem clip_exists (hw : 0 < w) (hb : 2*b ≤ radix w) (n : ℕ) (z : ℤ) :
    ∃ p : Un, Fits p n b ∧ atInt (radix w) p = clip w n b z :=
  mask_exists hw hb n _

theorem Fits.checked {p : Un} (hp : Fits p n a) (hw : 0 < w)
    (hb : 2*b ≤ radix w) (ha : a+b < radix w)
    (ht : clip w m b (atInt (radix w) p) = atInt (radix w) p) : Fits p m b := by
  obtain ⟨q,hq,h⟩ := clip_exists hw hb m (atInt (radix w) p)
  rwa [hp.unique hq ha (ht.symm.trans h.symm)]

theorem mask_grid (hw : 0 < w) (hn : 0 < n) (hb : 2*b ≤ radix w) (m v : ℕ) :
    ∃ p : Bi, Grid p n m b ∧ stamp (radix w) n p =
      (↑(v &&& ((2*b-1)*ones (radix w) (n*m))) : ℤ) - ↑(b*ones (radix w) (n*m)) := by
  have hg := radix_gt hw
  have ht : (2*b-1)*ones (radix w) n < radix (w*n) := by
    rw [radix,radix,pow_mul]
    exact block_lt hg (show 2*b-1 < radix w by omega) n
  have hu : radix (w*n) = (radix w)^n := by rw [radix,pow_mul]; rfl
  induction m generalizing v with
  | zero => exact ⟨0,Grid.zero _ _ _,by simp⟩
  | succ m ih =>
    obtain ⟨p,hp,he⟩ := ih (v / radix (w*n))
    obtain ⟨q,hq,huq⟩ := mask_exists hw hb n (v % radix (w*n))
    refine ⟨X*p+C q,hp.cons hq,?_⟩
    rw [map_add,map_mul,stamp_X,stamp_C,he,huq,group hw hn (m+1),
      ← mul_assoc,splice (Nat.mul_pos hw hn) _ _ ht,
      group hw hn m,ones_succ (radix_gt (Nat.mul_pos hw hn))]
    rw [← mul_assoc (2*b-1) (ones (radix w) n)]
    rw [← hu]
    push_cast
    ring

theorem grid_exists (hw : 0 < w) (hn : 0 < n) (hb : 2*b ≤ radix w) (m : ℕ) (z : ℤ) :
    ∃ p : Bi, Grid p n m b ∧ stamp (radix w) n p = clip w (n*m) b z :=
  mask_grid hw hn hb m _

theorem Grid.checked {p : Bi} (hp : Grid p n m a) (hw : 0 < w) (hn : 0 < n)
    (hb : 2*b ≤ radix w) (ha : a+b < radix w)
    (ht : clip w (n*l) b (stamp (radix w) n p) = stamp (radix w) n p) :
    Grid p n l b := by
  obtain ⟨q,hq,h⟩ := grid_exists hw hn hb l (stamp (radix w) n p)
  rwa [hp.unique hq (radix_gt hw) ha (ht.symm.trans h.symm)]

end HawkingRadiation.Pack
