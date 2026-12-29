import HawkingRadiation.PackWide

/-! # Bounding a signed polynomial by its coefficient sum -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

def costAbs (B : ℕ) : ℕ → ℤ → ℕ
  | 0,_ => 0
  | n+1,z => (low B z).natAbs + costAbs B n (hop B z)

variable {B n b : ℕ} {p : Un} {z : ℤ} {x v : ℝ}

theorem Fits.costAbs (hp : Fits p n b) (hb : 2*b < B) (hx : |x| ≤ 1) :
    |atReal x p| ≤ (Pack.costAbs B n (atInt B p) : ℝ) := by
  induction n generalizing p with
  | zero => simp [hp.empty,Pack.costAbs]
  | succ n ih =>
    obtain ⟨hh,hl⟩ := split_digit hp hb
    rw [Pack.costAbs,hl,hh]
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,atReal_X,atReal_C]
    push_cast
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,add_comm]
    exact add_le_add (by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]) ((mul_le_of_le_one_left (abs_nonneg _) hx).trans (ih hp.tail))

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

def fitsInput (z : ℤ) := clip bits 256 limit z == z

theorem input {z : ℤ} (h : fitsInput z) (x : ℝ) : ∃ v, Entry z 256 x v := by
  unfold fitsInput at h
  exact Entry.checked (beq_iff_eq.mp h) x

theorem Entry.sum_le {k : ℕ} (h : Entry z n x v) (hx : |x| ≤ 1)
    (ht : costAbs base n z ≤ k*unit) : |v| ≤ k := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  rw [abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  exact (hp.costAbs (by decide +kernel : 2*limit < base) hx).trans (by exact_mod_cast ht)

theorem Wide.sum_le {k : ℕ} (h : Wide n b z x v) (hb : 2*b < wide) (hx : |x| ≤ 1)
    (ht : costAbs wide n z ≤ k) : |v| ≤ k := by
  obtain ⟨p,hp,rfl,rfl⟩ := h
  exact (hp.costAbs hb hx).trans (by exact_mod_cast ht)

end HawkingRadiation.Pack
