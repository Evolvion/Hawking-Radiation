import HawkingRadiation.PackState

/-! # Packed polynomials on a single radial interval -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

/-- Row separation includes one unused slot for multiplication by
the affine physical frequency. -/
def stride (n : ℕ) : ℤ := ↑(base^(n+1))

structure Curve where
  full : ℤ
  diff : ℤ
  first : ℤ
  last : ℤ
  ok : Bool

def Curve.init : Curve := ⟨0,0,0,0,true⟩

/-- A shift performs the exact multiplication by a whole row
without using a general multiplication on the growing polynomial. -/
def rowShift (n : ℕ) (z : ℤ) : ℤ :=
  let v : ℤ := ↑(z.natAbs <<< (bits*(n+1)))
  if z < 0 then -v else v

theorem rowShift_eq (n : ℕ) (z : ℤ) : rowShift n z = stride n*z := by
  simp only [rowShift,Nat.shiftLeft_eq,stride,base,radix,pow_mul,Int.natCast_mul,
    Int.natCast_natAbs]
  split
  next hz => rw [abs_of_neg hz]; ring
  next hz => rw [abs_of_nonneg (not_lt.mp hz),mul_comm]

def Curve.push (n : ℕ) (z : ℤ) (c : Curve) : Curve :=
  ⟨rowShift n c.full+z, c.full+rowShift n c.diff, z, z+c.last,
    c.ok && clip bits n limit z == z⟩

/-- Each row gives the integer evaluation of a polynomial in x,
starting with the constant term in y. -/
def slow (n : ℕ) : List ℤ → Curve
  | [] => .init
  | z::zs => Curve.push n z (slow n zs)

def jump (n k : ℕ) (z : ℤ) : ℤ :=
  let v : ℤ := ↑(z.natAbs <<< (bits*(n+1)*k))
  if z < 0 then -v else v

theorem jump_eq (n k : ℕ) (z : ℤ) : jump n k z = stride n^k*z := by
  simp only [jump,Nat.shiftLeft_eq,stride,base,radix,pow_mul,Int.natCast_mul,
    Int.natCast_natAbs,Int.natCast_pow]
  split
  next hz => rw [abs_of_neg hz]; ring
  next hz => rw [abs_of_nonneg (not_lt.mp hz),mul_comm]

def join (n : ℕ) (m : ℕ) (a b : Curve) : Curve :=
  if m = 0 then b else
    ⟨a.full+jump n m b.full, a.diff+jump n m b.diff+jump n (m-1) (m*b.full),
      a.first,a.last+b.last,a.ok && b.ok⟩

theorem slow_append (n : ℕ) (r s : List ℤ) :
    slow n (r++s) = join n r.length (slow n r) (slow n s) := by
  induction r with
  | nil => simp [join]
  | cons z r ih =>
    rw [List.cons_append,slow,ih,List.length_cons,slow]
    cases r with
    | nil =>
      simp only [join,slow,Curve.init,Curve.push,List.length_nil,ite_eq_left,
        Nat.succ_ne_zero,jump_eq,rowShift_eq,pow_zero,pow_one,Nat.cast_one,one_mul,
        zero_add,add_zero,mul_zero,Bool.true_and]
      simp [add_comm,Bool.and_comm]
    | cons w r =>
      simp only [join,Curve.push,List.length_cons,Nat.succ_ne_zero,ite_false,jump_eq,rowShift_eq,
        Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ,Bool.and_assoc]
      congr 1 <;> first | ring | simp [Bool.and_comm]

/-- Divide the list of rows before shifting. This limits the sizes of
intermediate integer literals retained during kernel reduction. -/
def splitCurve (n : ℕ) : ℕ → List ℤ → Curve
  | 0,v => slow n v
  | k+1,v =>
    let m := v.length/2
    let a := v.take m
    join n a.length (splitCurve n k a) (splitCurve n k (v.drop m))

theorem splitCurve_eq (n k : ℕ) (v : List ℤ) : splitCurve n k v = slow n v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [splitCurve,ih,← slow_append,List.take_append_drop]

def along (n : ℕ) (rows : List ℤ) : Curve := splitCurve n 4 rows

structure Curve.Rep (c : Curve) (n m : ℕ) (p : Bi) : Prop where
  fits : Grid p n m limit
  full : stamp base (n+1) p = c.full
  diff : stamp base (n+1) (derivative p) = c.diff
  first : atInt base (p.coeff 0) = c.first
  last : atInt base (p.eval 1) = c.last

variable {n m b : ℕ} {p : Bi} {x : ℝ} {c : Curve}

theorem Curve.init_rep (n : ℕ) : Curve.init.Rep n 0 0 := by
  refine ⟨Grid.zero _ _ _,?_ ,?_ ,?_ ,?_⟩ <;> simp [init]

theorem Curve.Rep.push {z : ℤ} (h : c.Rep n m p) (e : clip bits n limit z = z) :
    ∃ q, (Curve.push n z c).Rep n (m+1) q := by
  obtain ⟨r,hr,he⟩ := clip_exists bits_pos limit_ok n z
  rw [e] at he
  change atInt base r = z at he
  refine ⟨X*p+C r,h.fits.cons hr,?_ ,?_ ,?_ ,?_⟩
  · rw [map_add,map_mul,stamp_X,stamp_C,h.full,he]
    exact congrArg (· + z) (rowShift_eq n c.full).symm
  · rw [derivative_add,derivative_mul,derivative_X,derivative_C,one_mul,
      add_zero,map_add,map_mul,stamp_X,h.diff,h.full]
    exact congrArg (c.full + ·) (rowShift_eq n c.diff).symm
  · rw [coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero,he]
    rfl
  · rw [eval_add,eval_mul,eval_X,eval_C,one_mul,map_add,h.last,he,add_comm]
    rfl

theorem slow_rep {rows : List ℤ} (h : (slow n rows).ok = true) :
    ∃ p, (slow n rows).Rep n rows.length p := by
  induction rows with
  | nil => exact ⟨0,Curve.init_rep n⟩
  | cons z zs ih =>
    simp only [slow,Curve.push,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨p,hp⟩ := ih h.1
    exact hp.push h.2

theorem along_rep {rows : List ℤ} (h : (along n rows).ok = true) :
    ∃ p, (along n rows).Rep n rows.length p := by
  rw [along,splitCurve_eq] at h ⊢
  exact slow_rep h

theorem Grid.eval_one (h : Grid p n m b) : Fits (p.eval 1) n (m*b) := by
  induction m generalizing p with
  | zero => rw [h.empty,eval_zero]; apply Fits.zero
  | succ m ih =>
    rw [← X_mul_divX_add p,eval_add,eval_mul,eval_X,eval_C,one_mul,
      Nat.succ_mul]
    simpa only [max_self] using (ih h.tail).add (h.cap 0)

theorem value_one (x : ℝ) (p : Bi) :
    value x 1 p = atReal x (p.eval 1) := by
  change eval₂ (atReal x) 1 p = _
  rw [← eval₂_at_apply,map_one]

theorem value_zero (x : ℝ) (p : Bi) :
    value x 0 p = atReal x (p.coeff 0) := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [map_add,map_mul,value_X,zero_mul,zero_add,value_C]

theorem Curve.Rep.atFirst (h : c.Rep n m p) (x : ℝ) :
    Entry c.first n x (value x 0 p/unit) :=
  ⟨p.coeff 0,h.fits.cap 0,h.first,by rw [value_zero]⟩

theorem Curve.Rep.atLast (h : c.Rep n m p) (hm : m ≤ 512)
    (ht : clip bits n limit c.last = c.last) (x : ℝ) :
    Entry c.last n x (value x 1 p/unit) := by
  refine ⟨p.eval 1,h.fits.eval_one.checked bits_pos limit_ok ?_ ?_,h.last,by rw [value_one]⟩
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right limit hm) limit)
      (by decide +kernel)
  · change clip bits n limit (atInt base _) = atInt base _
    rwa [h.last]

end HawkingRadiation.Pack
