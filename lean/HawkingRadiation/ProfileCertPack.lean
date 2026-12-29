import HawkingRadiation.ProfileCertMask

/-! # Exact signed polynomial arithmetic with a certified error test

A block stores a packed integer and an upper bound on the sum of absolute
coefficients. The latter is propagated by triangle and product inequalities.
The list constructions used in the proof never need to be evaluated when
checking a concrete residual. -/

namespace HawkingRadiation.ProfileCert

namespace Series

def val (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a::p => a + x * val x p

def enc (b : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::p => a + radix b * enc b p

def cost : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs + cost p

theorem test_nonneg {b n : ℕ} {x : ℝ} (hx : 0 ≤ x) (p : List ℤ)
    (hp : cost p < 2^b) (ht : test b n (enc b p) = true) : 0 ≤ val x p := by
  induction p generalizing n with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [cost] at hp
    obtain ⟨ha,hp'⟩ := test_cons (a := a) (z := enc b p) (by omega) ht
    exact add_nonneg (by exact_mod_cast ha) (mul_nonneg hx (ih (by omega) hp'))

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, c::q => (a+c)::plus p q

def times (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | c::q => (a*c)::times a q

def prod : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => plus (times a q) (0::prod p q)

theorem plus_spec (x : ℝ) (b : ℕ) (p q : List ℤ) :
    val x (plus p q) = val x p + val x q ∧
    enc b (plus p q) = enc b p + enc b q ∧ cost (plus p q) ≤ cost p + cost q := by
  induction p generalizing q with
  | nil => simp [plus,val,enc,cost]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val,enc,cost]
    | cons c q =>
      obtain ⟨hr,hi,hc⟩ := ih q
      simp only [plus,val,enc,cost,hr,hi,Int.cast_add]
      exact ⟨by ring, by ring, by have := Int.natAbs_add_le a c; omega⟩

theorem times_spec (x : ℝ) (b : ℕ) (a : ℤ) (p : List ℤ) :
    val x (times a p) = a * val x p ∧
    enc b (times a p) = a * enc b p ∧ cost (times a p) = a.natAbs * cost p := by
  induction p with
  | nil => simp [times,val,enc,cost]
  | cons c p ih =>
    obtain ⟨hr,hi,hc⟩ := ih
    simp only [times,val,enc,cost,hr,hi,hc,Int.cast_mul,Int.natAbs_mul]
    exact ⟨by ring, by ring, by ring⟩

theorem prod_spec (x : ℝ) (b : ℕ) (p q : List ℤ) :
    val x (prod p q) = val x p * val x q ∧
    enc b (prod p q) = enc b p * enc b q ∧ cost (prod p q) ≤ cost p * cost q := by
  induction p with
  | nil => simp [prod,val,enc,cost]
  | cons a p ih =>
    obtain ⟨hr,hi,hc⟩ := ih
    obtain ⟨ha,hb,hd⟩ := plus_spec x b (times a q) (0::prod p q)
    obtain ⟨he,hf,hg⟩ := times_spec x b a q
    simp only [prod,ha,hb,he,hf,val,enc,hr,hi,cost,Int.cast_zero]
    refine ⟨by ring,by ring,hd.trans ?_⟩
    rw [hg,cost,Int.natAbs_zero,zero_add,add_mul]
    exact Nat.add_le_add_left hc _

theorem const_spec (b n t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    let q := List.replicate n (t:ℤ)
    val x q ≤ (n:ℝ) * t ∧ enc b q = (slots b n:ℤ) * t ∧ cost q = n*t := by
  induction n with
  | zero => simp [val,enc,cost,slots]
  | succ n ih =>
    obtain ⟨hv,he,hc⟩ := ih
    simp only [List.replicate_succ,val,enc,cost,he,hc,slots,Int.natAbs_natCast]
    push_cast
    refine ⟨?_,by ring,by ring⟩
    have hu := (mul_le_mul_of_nonneg_left hv hx.1).trans (mul_le_mul_of_nonneg_right hx.2 (by positivity))
    linarith only [hu]

end Series

structure Block where
  z : ℤ
  h : ℕ

namespace Block
open Series

def valid (v : Block) (b : ℕ) (x r : ℝ) : Prop :=
  ∃ p : List ℤ, val x p = r ∧ enc b p = v.z ∧ cost p ≤ v.h

def single (a : ℤ) : Block := ⟨a,a.natAbs⟩
def ofList (b : ℕ) (p : List ℤ) : Block := ⟨enc b p,cost p⟩
def add (u v : Block) : Block := ⟨u.z+v.z,u.h+v.h⟩
def scale (a : ℤ) (v : Block) : Block := ⟨a*v.z,a.natAbs*v.h⟩
def sub (u v : Block) : Block := ⟨u.z-v.z,u.h+v.h⟩
def mul (u v : Block) : Block := ⟨u.z*v.z,u.h*v.h⟩

instance : Add Block := ⟨add⟩
instance : Sub Block := ⟨sub⟩
instance : Mul Block := ⟨mul⟩

variable {b n t : ℕ} {x r s : ℝ} {u v : Block}

theorem valid_single (a : ℤ) : (single a).valid b x a :=
  ⟨[a],by simp [val],by simp [enc,single],by simp [cost,single]⟩

theorem valid_list (b : ℕ) (x : ℝ) (p : List ℤ) : (ofList b p).valid b x (val x p) :=
  ⟨p,rfl,rfl,le_rfl⟩

theorem valid.add (hu : u.valid b x r) (hv : v.valid b x s) : (u+v).valid b x (r+s) := by
  obtain ⟨p,hp,he,hc⟩ := hu
  obtain ⟨q,hq,hf,hd⟩ := hv
  obtain ⟨hi,hj,hk⟩ := plus_spec x b p q
  exact ⟨_,hi.trans (by rw [hp,hq]),hj.trans (by rw [he,hf];rfl),
    hk.trans (Nat.add_le_add hc hd)⟩

theorem valid.scale (hv : v.valid b x s) (a : ℤ) : (scale a v).valid b x (a*s) := by
  obtain ⟨q,hq,hf,hd⟩ := hv
  obtain ⟨hi,hj,hk⟩ := times_spec x b a q
  exact ⟨_,hi.trans (by rw [hq]),hj.trans (by rw [hf];rfl),
    hk.le.trans (Nat.mul_le_mul_left _ hd)⟩

theorem valid.sub (hu : u.valid b x r) (hv : v.valid b x s) : (u-v).valid b x (r-s) := by
  have he : u-v = u + Block.scale (-1) v := by
    change Block.sub u v = Block.add u (Block.scale (-1) v)
    simp [Block.sub,Block.add,Block.scale,sub_eq_add_neg]
  rw [he]
  simpa [sub_eq_add_neg] using hu.add (hv.scale (-1))

theorem valid.mul (hu : u.valid b x r) (hv : v.valid b x s) : (u*v).valid b x (r*s) := by
  obtain ⟨p,hp,he,hc⟩ := hu
  obtain ⟨q,hq,hf,hd⟩ := hv
  obtain ⟨hi,hj,hk⟩ := prod_spec x b p q
  exact ⟨_,hi.trans (by rw [hp,hq]),hj.trans (by rw [he,hf];rfl),
    hk.trans (Nat.mul_le_mul hc hd)⟩

/-- All coefficients have absolute value at most t. The count n may be an
upper bound on the number of coefficients. Higher nonzero coefficients
would fail a sign or width test. -/
def check (b n t : ℕ) (v : Block) : Bool :=
  let center : ℤ := slots b n * t
  decide (v.h + n*t < 2^b) && test b n (center + v.z) && test b n (center - v.z)

theorem valid.bound (hv : v.valid b x r) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : check b n t v = true) : |r| ≤ (n:ℝ)*t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hr,hk,hz⟩ := const_spec b n t hx
  have hq : (⟨↑(slots b n)*t,n*t⟩ : Block).valid b x (val x (List.replicate n (t:ℤ))) :=
    ⟨_,rfl,hk,hz.le⟩
  have aux {w : Block} {a : ℝ} (hw : w.valid b x a)
      (hh : w.h < 2^b) (hu : test b n w.z = true) : 0 ≤ a := by
    obtain ⟨p,rfl,he,hc⟩ := hw
    rw [← he] at hu
    exact test_nonneg hx.1 p (hc.trans_lt hh) hu
  have hn := aux (hq.add hv) (show n*t+v.h < _ by rw [add_comm]; exact ht.1.1) ht.1.2
  have hp := aux (hq.sub hv) (show n*t+v.h < _ by rw [add_comm]; exact ht.1.1) ht.2
  exact abs_le.mpr ⟨by linarith only [hn,hr],by linarith only [hp,hr]⟩

end Block
end HawkingRadiation.ProfileCert
