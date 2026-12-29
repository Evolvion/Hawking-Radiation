import HawkingRadiation.PackState

/-! # Exact change of radix for the matching polynomials -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

/-- The matching tests use products of as many as nine entries.
They are formed in a wider radix than the radial calculation. -/
def wideBits : ℕ := 1536
def wide : ℕ := radix wideBits

def hop (B : ℕ) (z : ℤ) := (z+(↑(B/2):ℤ))/B
def low (B : ℕ) (z : ℤ) := z-(B:ℤ)*hop B z

def recode (B W : ℕ) : ℕ → ℤ → ℤ
  | 0,_ => 0
  | n+1,z => low B z + W*recode B W n (hop B z)

def spread (z : ℤ) := recode base wide 256 z

variable {B W n b m : ℕ} {p q : Un} {z u : ℤ} {x v w : ℝ}

theorem split_digit (hp : Fits p (n+1) b) (hb : 2*b < B) :
    hop B (atInt B p) = atInt B p.divX ∧ low B (atInt B p) = p.coeff 0 := by
  have he : atInt B p = B*atInt B p.divX+p.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,atInt_X,atInt_C]
  have hc := abs_le.mp (hp.cap 0)
  have he₁ : 0 ≤ p.coeff 0+(↑(B/2):ℤ) := by omega
  have he₂ : p.coeff 0+(↑(B/2):ℤ) < (↑B:ℤ) := by omega
  have hs : hop B (atInt B p) = atInt B p.divX := by
    rw [hop,he,add_assoc,add_comm,Int.add_mul_ediv_left _ _ (by omega : (B:ℤ) ≠ 0),
      Int.ediv_eq_zero_of_lt he₁ he₂,zero_add]
  exact ⟨hs,by rw [low,hs,he,add_sub_cancel_left]⟩

theorem Fits.recode (hp : Fits p n b) (hb : 2*b < B) (W : ℕ) :
    Pack.recode B W n (atInt B p) = atInt W p := by
  induction n generalizing p with
  | zero => rw [hp.empty,Pack.recode,map_zero]
  | succ n ih =>
    obtain ⟨hh,hl⟩ := split_digit hp hb
    rw [Pack.recode,hl,hh,ih hp.tail]
    conv_rhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,atInt_X,atInt_C,add_comm]

theorem Fits.spread (hp : Fits p n limit) (hn : n ≤ 256) :
    Pack.spread (atInt base p) = atInt wide p :=
  (hp.weaken hn le_rfl).recode (by decide +kernel) wide

/-- The arithmetic in a matching product is exact. The last argument
already includes its power of the fixed-point denominator. -/
def Wide (n b : ℕ) (z : ℤ) (x v : ℝ) : Prop :=
  ∃ p : Un, Fits p n b ∧ atInt wide p = z ∧ atReal x p = v

theorem Entry.wide (h : Entry z n x v) (hn : n ≤ 256) :
    Wide n limit (spread z) x (unit*v) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  exact ⟨p,hp,(hp.spread hn).symm,by rw [mul_div_cancel₀ _ unit_pos.ne']⟩

namespace Wide

variable {a : ℕ}

theorem weaken (h : Wide n a z x v) (hn : n ≤ m) (ha : a ≤ b) : Wide m b z x v := by
  obtain ⟨p,hp,e,f⟩ := h
  exact ⟨p,hp.weaken hn ha,e,f⟩

theorem add (h : Wide n a z x v) (k : Wide m b u x w) :
    Wide (max n m) (a+b) (z+u) x (v+w) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := k
  exact ⟨p+q,hp.add hq,map_add ..,map_add ..⟩

theorem sub (h : Wide n a z x v) (k : Wide m b u x w) :
    Wide (max n m) (a+b) (z-u) x (v-w) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := k
  exact ⟨p-q,hp.sub hq,map_sub ..,map_sub ..⟩

theorem mul (h : Wide n a z x v) (k : Wide m b u x w) :
    Wide (n+m-1) ((n+m)*a*b) (z*u) x (v*w) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := k
  exact ⟨p*q,hp.mul hq,map_mul ..,map_mul ..⟩

theorem const (a : ℕ) (x : ℝ) : Wide 1 a a x a :=
  ⟨C a,Fits.const (by rw [abs_of_nonneg (by positivity)]),atInt_C ..,by simp⟩

theorem certify (h : Wide n a z x v) (ha : a+b < wide) (hb : 2*b ≤ wide)
    (hx : |x| ≤ 1) (ht : clip wideBits m b z = z) : |v| ≤ m*(b:ℝ) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  exact (hp.checked (by decide : 0 < wideBits) hb ha ht).estimate hx

end Wide

end HawkingRadiation.Pack
