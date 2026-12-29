import HawkingRadiation.PrecisionThermalSeries
import HawkingRadiation.WarmBoxes

/-! # Integer certificates for finite sums and real logarithms -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Finite.Precision

open HawkingRadiation.Uniform.Warm

/-- Twice the logarithm series in atanh coordinates, divided by two
until the final step. The first entry encloses the partial sum, the
second encloses the next power. -/
def oddSeries (a b : ℕ) : ℕ → Box × Box
  | 0 => ((0,0),ratio unit a b)
  | j+1 =>
    let h := oddSeries a b j
    (plus h.1 (ratio h.2 1 (2*j+1)),ratio h.2 (a^2) (b^2))

def logDiv (a b count : ℕ) : Box :=
  let h := oddSeries a b count
  plus (ratio h.1 2 1) (0,(ratio h.2 3 1).2)

def degree (j : ℕ) := if j < 3 then 22 else if j < 9 then 12 else if j < 30 then 9 else 6

/-- After n steps the entries enclose the sum of log(j)/j⁶ for
1 ≤ j ≤ n and the logarithm of n+1, respectively. -/
def logSum : ℕ → Box × Box
  | 0 => ((0,0),(0,0))
  | n+1 =>
    let h := logSum n
    (plus h.1 (ratio h.2 1 ((n+1)^6)),plus h.2 (logDiv 1 (2*(n+1)+1) (degree (n+1))))

def fiveSum : ℕ → Box
  | 0 => (0,0)
  | n+1 => plus (fiveSum n) (ratio unit 1 ((n+1)^5))

variable {a b n : ℕ}

theorem oddSeries_ok (hb : 0 < b) (a n : ℕ) :
    let x := (a:ℝ)/b
    Encl (oddSeries a b n).1 (∑ i ∈ Finset.range n, x^(2*i+1)/(2*i+1)) ∧
    Encl (oddSeries a b n).2 (x^(2*n+1)) := by
  induction n with
  | zero =>
    simp only [oddSeries,Finset.range_zero,Finset.sum_empty,mul_zero,zero_add,pow_one]
    exact ⟨Encl.zero,by simpa only [one_mul] using Encl.one.scale a hb⟩
  | succ n ih =>
    simp only [oddSeries,Finset.sum_range_succ]
    have hu := ih.2.scale 1 (by positivity : 0 < 2*n+1)
    have hv := ih.2.scale (a^2) (by positivity : 0 < b^2)
    push_cast at hu hv
    rw [mul_one] at hu
    refine ⟨ih.1.add hu,?_⟩
    rw [show 2*n.succ+1 = (2*n+1)+2 by omega,pow_add,div_pow _ _ 2,mul_div_assoc']
    exact hv

theorem logDiv_ok (hb : 0 < b) (ha : 3*a ≤ b) (n : ℕ) :
    let x := (a:ℝ)/b
    Encl (logDiv a b n) (log ((1+x)/(1-x))) := by
  let x := (a:ℝ)/b
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : x ≤ 1/3 := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast ha
  have hv : x < 1 := by linarith
  let s := ∑ i ∈ Finset.range n, x^(2*i+1)/(2*i+1)
  have he : s ≤ 1/2*log ((1+x)/(1-x)) := sum_range_le_log_div hx hv _
  have hf : 1/2*log ((1+x)/(1-x)) ≤ s+x^(2*n+1)/(1-x^2) := log_div_le_sum_range_add hx hv _
  have hh : x^(2*n+1)/(1-x^2) ≤ 3/2*x^(2*n+1) := by
    rw [div_le_iff₀ (by nlinarith : 0 < 1-x^2)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 1 ≤ 3/2*(1-x^2) by nlinarith) (pow_nonneg hx (2*n+1))]
  obtain ⟨hp,hq⟩ := oddSeries_ok hb a n
  have hp' := hp.scale 2 (by decide : 0 < 1)
  have hq' := hq.scale 3 (by decide : 0 < 1)
  simp only [Nat.cast_one,Nat.cast_ofNat,div_one] at hp' hq'
  have hr : Encl (0,(ratio (oddSeries a b n).2 3 1).2) (log ((1+x)/(1-x))-s*2) := by
    refine ⟨?_,le_trans ?_ hq'.2⟩
    · simp only [val,Nat.cast_zero,zero_div]; linarith
    change _ ≤ x^(2*n+1)*3
    linarith only [hf,hh]
  simpa only [show s*2+(log ((1+x)/(1-x))-s*2) = log ((1+x)/(1-x)) by ring] using
    (show Encl (logDiv a b n) (s*2+(log ((1+x)/(1-x))-s*2)) from hp'.add hr)

theorem logSum_ok (n : ℕ) :
    Encl (logSum n).1 (initial six n) ∧ Encl (logSum n).2 (log ((n:ℝ)+1)) := by
  induction n with
  | zero => simp [initial,logSum,Encl.zero]
  | succ n ih =>
    have hh := ih.2.scale 1 (by positivity : 0 < (n+1)^6)
    have hl := logDiv_ok (a := 1) (b := 2*(n+1)+1) (by omega) (by omega) (degree (n+1))
    push_cast at hh hl
    rw [mul_one] at hh
    simp only [logSum,Nat.cast_succ]
    refine ⟨?_,?_⟩
    · rw [initial,Finset.sum_range_succ]
      exact ih.1.add hh
    have hu : log (n+1+1:ℝ) = log (n+1:ℝ) +
        log ((1+1/(2*((n:ℝ)+1)+1))/(1-1/(2*((n:ℝ)+1)+1))) := by
      have ht : 0 < 1-1/(2*((n:ℝ)+1)+1) := by
        rw [sub_pos,div_lt_iff₀ (by positivity)]
        linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      rw [← log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    rw [hu]
    exact ih.2.add hl

theorem fiveSum_ok (n : ℕ) : Encl (fiveSum n) (initial five n) := by
  induction n with
  | zero => simp [initial,fiveSum,Encl.zero]
  | succ n ih =>
    have hh := Encl.one.scale 1 (by positivity : 0 < (n+1)^5)
    push_cast at hh
    rw [one_mul] at hh
    rw [initial,Finset.sum_range_succ,fiveSum]
    exact ih.add hh

end HawkingRadiation.Finite.Precision
