import HawkingRadiation.PackGenerate
import HawkingRadiation.PackField
import HawkingRadiation.WaveCertMatch

/-! # Uniform two-variable residual checks at the open ends -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

/-- A signed integer stamp represents a rectangular polynomial on
the frequency-radius square, divided by the fixed-point denominator. -/
def Slot (n k l : ℕ) (x y : ℝ) (z : ℤ) (u : ℝ) : Prop :=
  ∃ p : Bi, Grid p k l limit ∧ stamp base (n+1) p = z ∧ value x y p / unit = u

abbrev Factor (n : ℕ) := Slot n 2 96
abbrev Cell (n : ℕ) := Slot n n 128

/-- Sums of k products, still before division by the squared denominator. -/
def Products (n k : ℕ) (x y : ℝ) (z : ℤ) (u : ℝ) : Prop :=
  ∃ p : Bi, Grid p (n+1) 224 (k*2^312) ∧ stamp base (n+1) p = z ∧
    value x y p / (unit:ℝ)^2 = u

variable {n k l m : ℕ} {x y u v : ℝ} {a b : ℤ}

theorem Slot.zero (n k l : ℕ) (x y : ℝ) : Slot n k l x y 0 0 :=
  ⟨0,Grid.zero _ _ _,map_zero _,by simp⟩

theorem Slot.neg (h : Slot n k l x y a u) : Slot n k l x y (-a) (-u) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  exact ⟨-p,hp.neg,map_neg ..,by rw [map_neg,neg_div]⟩

theorem Slot.mul (h : Factor n x y a u) (g : Cell n x y b v) (hn : n ≤ 128) :
    Products n 1 x y (a*b) (u*v) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := g
  refine ⟨p*q,(hp.mul hq).weaken (by omega) (by decide) ?_,map_mul ..,?_⟩
  · exact le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hn 2))))
      (by decide +kernel)
  rw [map_mul,div_mul_div_comm,sq]

theorem Products.add (h : Products n k x y a u) (g : Products n l x y b v) :
    Products n (k+l) x y (a+b) (u+v) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := g
  exact ⟨p+q,by simpa only [max_self,Nat.add_mul] using hp.add hq,
    map_add ..,by rw [map_add,add_div]⟩

theorem Products.sub (h : Products n k x y a u) (g : Products n l x y b v) :
    Products n (k+l) x y (a-b) (u-v) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  obtain ⟨q,hq,rfl,rfl⟩ := g
  exact ⟨p-q,by simpa only [max_self,Nat.add_mul] using hp.sub hq,
    map_sub ..,by rw [map_sub,sub_div]⟩

/-- This tests all coefficients and the degrees of the residual,
including the high powers of the trial polynomials after differentiation. -/
def smallResidual (n m : ℕ) (a : ℤ) : Bool :=
  if a == 0 then true else clip bits ((n+1)*m) (2^158) a == a

theorem Products.checked (h : Products n k x y a u) (hn : n ≤ 128) (hk : k ≤ 16)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hs : smallResidual n m a) :
    |u| ≤ (m : ℝ) * (2/10^18) := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  have hb : k*2^312 + 2^158 < base := by
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) (by decide +kernel)
  have he : Grid p (n+1) m (2^158) := by
    unfold smallResidual at hs
    split at hs
    next ht =>
      rw [hp.smallZero (radix_gt bits_pos) (show k*2^312 < base by omega) (beq_iff_eq.mp ht)]
      exact Grid.zero _ _ _
    next =>
      exact hp.checked bits_pos (Nat.succ_pos _) (by decide +kernel) hb (beq_iff_eq.mp hs)
  rw [abs_div,abs_of_nonneg (sq_nonneg (unit:ℝ)),div_le_iff₀ (by have := unit_pos; positivity)]
  have he' := he.estimate hx hy
  have hL : (↑(n+1) : ℝ) ≤ 129 := by exact_mod_cast (show n+1 ≤ 129 by omega)
  refine he'.trans ?_
  rw [mul_assoc (m:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hL (by positivity)).trans (by norm_num [unit])


/-- Coefficients of our trial polynomials are at most two in absolute
value after rescaling. This is checked separately to control perturbations
of the physical metric coefficients. -/
def compact (n m : ℕ) (z : ℤ) := clip bits ((n+1)*m) (2*unit) z == z

structure Tight (c : Curve) (n : ℕ) (p : Bi) : Prop extends c.Rep n 128 p where
  bound : Grid p n 128 (2*unit)

variable {c : Curve} {p : Bi}

theorem tighten (h : c.Rep n 128 p) (e : compact n m c.full) : Tight c n p := by
  have hc := (h.fits.weaken (Nat.le_succ n) le_rfl le_rfl).checked bits_pos
    (Nat.succ_pos _) (b := 2*unit) (l := m) (by decide +kernel) (by decide +kernel)
    (by change clip bits ((n+1)*m) (2*unit) (stamp base _ _) = stamp base _ _
        rw [h.full]
        exact beq_iff_eq.mp e)
  exact ⟨h,h.fits.stop,fun j => ⟨(h.fits.cap j).stop,(hc.cap j).cap⟩⟩

theorem Tight.zero (n : ℕ) : Tight Curve.init n 0 :=
  ⟨(Curve.init_rep n).pad (by decide),Grid.zero _ _ _⟩

theorem Tight.cell (h : Tight c n p) (x y : ℝ) :
    Cell n x y c.full (value x y p/unit) := ⟨p,h.fits,h.full,rfl⟩

theorem Tight.speed (h : Tight c n p) (x y : ℝ) :
    Cell n x y c.diff (value x y (derivative p)/unit) :=
  ⟨derivative p,h.bound.deriv.weaken le_rfl (by decide) (by decide +kernel),h.diff,rfl⟩

theorem small_value (h : Grid p n 128 (2^127)) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y p/unit| ≤ 10^9 := by
  rw [abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  exact ((h.weaken hn le_rfl le_rfl).estimate hx hy).trans (by norm_num [unit])

theorem Tight.bounded (h : Tight c n p) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y p/unit| ≤ 10^9 :=
  small_value (h.bound.weaken le_rfl le_rfl (by decide +kernel)) hn hx hy

theorem Tight.derivBound (h : Tight c n p) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y (derivative p)/unit| ≤ 10^9 :=
  small_value (h.bound.deriv.weaken le_rfl (by decide) (by decide +kernel)) hn hx hy

theorem Tight.accelBound (h : Tight c n p) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y (derivative (derivative p))/unit| ≤ 10^9 :=
  small_value (h.bound.deriv.deriv.weaken le_rfl (by decide) (by decide +kernel)) hn hx hy



theorem ofRate {v : List (ℤ × ℤ)} (h : rateFit v) (n : ℕ) (x y : ℝ) :
    Factor n x y (rateCode n v) (rateEval x y v/unit) := by
  obtain ⟨p,hp,he,h⟩ := rateCode_rep h n
  exact ⟨p,hp,he,by rw [h]⟩

theorem scalar (h : |a| ≤ (limit:ℤ)) (n : ℕ) (x y : ℝ) :
    Factor n x y a (a/unit) := by
  exact ⟨C (C a),(Grid.const (Fits.const h)).weaken (by decide) (by decide) le_rfl,
    by simp,by simp⟩

theorem unity (n : ℕ) (x y : ℝ) : Factor n x y unit 1 := by
  have he := scalar (a := (unit:ℤ)) (by decide +kernel) n x y
  rwa [Int.cast_natCast,div_self (ne_of_gt unit_pos)] at he

theorem ofEntry (h : Entry a n x u) (y : ℝ) : Cell n x y a u := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  exact ⟨C p,(Grid.const hp).weaken le_rfl (by decide) le_rfl,stamp_C ..,by rw [value_C]⟩

theorem Tight.lastCell (h : Tight c n p) (x y : ℝ) :
    Cell n x y c.last (value x 1 p/unit) := by
  refine ⟨p.eval 1 |> C, (Grid.const h.bound.eval_one).weaken le_rfl (by decide)
    (by decide +kernel),?_,?_⟩
  · rw [stamp_C,h.last]
  rw [value_C,value_one]

end HawkingRadiation.WaveCert
