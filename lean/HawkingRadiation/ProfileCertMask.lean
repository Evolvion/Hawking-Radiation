import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Signed coefficient checks by Kronecker substitution

An integer polynomial whose coefficient norm is less than half the radix
can be checked for coefficientwise nonnegativity in one masked comparison.
A negative coefficient would set the top bit of the first negative digit.
No untrusted multiplication or bitwise oracle enters the proof. -/

namespace HawkingRadiation.ProfileCert

def radix (b : ℕ) := 2 ^ (b+1)

def slots (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + radix b * slots b n

def mask (b n : ℕ) := 2^b * slots b n

theorem radix_pos (b : ℕ) : 0 < radix b := by unfold radix; positivity

theorem radix_double (b : ℕ) : radix b = 2^b + 2^b := by
  rw [radix, pow_succ, Nat.mul_two]

theorem mask_succ (b n : ℕ) : mask b (n+1) = 2^b + radix b * mask b n := by
  simp only [mask, slots]
  ring

def Clear (b n u : ℕ) : Prop :=
  u < radix b ^ n ∧ u &&& mask b n = 0

private theorem clear_first {b n u : ℕ} (h : Clear b (n+1) u) : u % radix b < 2 ^ b := by
  have hm : mask b (n+1) % (2 ^ (b+1)) = 2 ^ b := by
    change mask b (n+1) % radix b = _
    rw [mask_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    rw [radix_double]
    exact Nat.lt_add_of_pos_right (by positivity)
  have he : (mask b (n+1)).testBit b = true := by
    have hh := congrArg (fun z : ℕ => z.testBit b) hm
    simpa [Nat.testBit_mod_two_pow,Nat.testBit_two_pow] using hh
  have hu : u.testBit b = false := by
    have hh := congrArg (fun z : ℕ => z.testBit b) h.2
    simpa [Nat.testBit_and,he] using hh
  rw [Nat.testBit_eq_decide_div_mod_eq] at hu
  have hz : u / 2^b % 2 = 0 := by
    simp only [decide_eq_false_iff_not] at hu
    exact (Nat.mod_two_eq_zero_or_one _).resolve_right hu
  rw [radix, pow_succ]
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b)).mp
    (show u % (2^b * 2) / 2^b < 1 from ?_) |>.trans_le
  · simp
  rw [Nat.mod_mul_right_div_self,hz]
  decide

private theorem clear_tail {b n u : ℕ} (h : Clear b (n+1) u) :
    Clear b n (u / radix b) := by
  refine ⟨(Nat.div_lt_iff_lt_mul (radix_pos b)).mpr (by rw [← pow_succ]; exact h.1), ?_⟩
  have hm : mask b (n+1) / radix b = mask b n := by
    rw [mask_succ, Nat.add_mul_div_left _ _ (radix_pos b), Nat.div_eq_of_lt, zero_add]
    rw [radix_double]
    exact Nat.lt_add_of_pos_right (by positivity)
  rw [← hm, radix, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  have hh := congrArg (fun z : ℕ => z.testBit (b+1+i)) h.2
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] using hh

/-- Conversion from a signed integer to an unsigned bit test includes
independent sign and total width checks. -/
def test (b n : ℕ) (u : ℤ) : Bool :=
  decide (0 ≤ u) && decide (u.toNat < radix b ^ n) && decide (u.toNat &&& mask b n = 0)

theorem test_spec (b n : ℕ) (u : ℤ) :
    test b n u = true ↔ 0 ≤ u ∧ Clear b n u.toNat := by
  simp [test,Clear,and_assoc]

private theorem zero_digit {a z : ℤ} {b : ℕ}
    (ha : a.natAbs < 2^b) (hz : a + radix b * z = 0) : a = 0 ∧ z = 0 := by
  have hb : (0:ℤ) < radix b := by exact_mod_cast radix_pos b
  have hs : |a| < (radix b : ℤ) := by
    rw [← Int.natCast_natAbs, radix_double]
    exact_mod_cast Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have he : z = 0 := by
    rcases lt_trichotomy z 0 with h|h|h
    · have h1 := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hb.le
      linarith only [hz,h1,(abs_lt.mp hs).2]
    · exact h
    · have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) hb.le
      linarith only [hz,h1,(abs_lt.mp hs).1]
  exact ⟨by simpa [he] using hz,he⟩

theorem test_cons {a z : ℤ} {b n : ℕ} (ha : a.natAbs < 2^b)
    (ht : test b n (a + radix b * z) = true) :
    0 ≤ a ∧ test b (n-1) z = true := by
  rw [test_spec] at ht ⊢
  cases n with
  | zero =>
    have hz : (a + radix b * z).toNat < 1 := by simpa using ht.2.1
    obtain ⟨he,hz'⟩ := zero_digit ha (z := z) (by omega)
    simp [he,hz',Clear]
  | succ n =>
    have hu := clear_first ht.2
    have hv := clear_tail ht.2
    have ha' : |a| < (2:ℤ)^b := by rw [← Int.natCast_natAbs]; exact_mod_cast ha
    have hs : (radix b:ℤ) = 2^b + 2^b := by exact_mod_cast radix_double b
    have hpos : 0 ≤ a := by
      by_contra! h
      have hh : (↑((a + radix b * z).toNat % radix b) : ℤ) < 2^b := by exact_mod_cast hu
      rw [Int.natCast_mod, Int.toNat_of_nonneg ht.1,
        show a + radix b * z = (a + radix b) + (z-1)*radix b by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt] at hh
      · linarith only [hh,hs,(abs_lt.mp ha').1]
      · linarith only [hs,(abs_lt.mp ha').1,(abs_lt.mp ha').2]
      · linarith only [h]
    have he : ↑((a + radix b * z).toNat / radix b) = z := by
      rw [Int.natCast_ediv, Int.toNat_of_nonneg ht.1, mul_comm (radix b : ℤ),
        Int.add_mul_ediv_right _ _ (by exact_mod_cast (radix_pos b).ne'),
        Int.ediv_eq_zero_of_lt hpos, zero_add]
      linarith only [hs,(abs_lt.mp ha').1,(abs_lt.mp ha').2]
    refine ⟨hpos,?_,?_⟩
    · rw [← he]; exact Int.natCast_nonneg _
    · rw [← he, Int.toNat_natCast]
      exact hv

end HawkingRadiation.ProfileCert
