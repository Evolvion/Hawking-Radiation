import HawkingRadiation.ColdWallCheckerBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Cosine and sinc enclosures by backward positive tails -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm Filter
open scoped Topology
noncomputable section

private def coeff (d : ℝ) (m n : ℕ) :=
  d^(2*n) * (m.factorial:ℝ) / ↑((m+2*n).factorial)

private def step (d : ℝ) (m : ℕ) := d^2 / ((m+1:ℝ)*(m+2:ℝ))

private def series (d : ℝ) (m n : ℕ) := (-1)^n * coeff d m n

variable {d z : ℝ} {a b m : ℕ}

private lemma coeff_zero (d : ℝ) (m : ℕ) : coeff d m 0 = 1 := by
  simp [coeff,(Nat.factorial_pos m).ne']

private lemma shift (d : ℝ) (m n : ℕ) :
    series d m (n+1) = -(step d m) * series d (m+2) n := by
  simp only [series,coeff,step,pow_succ (-1:ℝ),
    show 2*(n+1) = 2*n+2 by omega,pow_add,Nat.factorial_succ]
  push_cast
  ring_nf
  field_simp
  ring

private lemma coeff_anti (hp : 0 < d) (hu : d ≤ 2.81) (hm : 2 ≤ m) :
    Antitone (coeff d m) := by
  apply antitone_nat_of_succ_le
  intro n
  have hh : coeff d m (n+1) = step d (m+2*n)*coeff d m n := by
    unfold coeff step
    rw [show m+2*(n+1) = m+2*n+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
      show 2*(n+1) = 2*n+2 by omega,pow_add]
    push_cast
    field_simp
    ring
  rw [hh]
  apply mul_le_of_le_one_left (by unfold coeff; positivity)
  have he : (2:ℝ) ≤ ↑(m+2*n) := by exact_mod_cast (show 2 ≤ m+2*n by omega)
  rw [step,div_le_one (by positivity)]
  nlinarith [pow_le_pow_left₀ hp.le hu 2]

private lemma normalized (hp : 0 < d) (hu : d ≤ 2.81) (hm : 2 ≤ m)
    (hs : HasSum (series d m) z) : z ∈ Icc (0:ℝ) 1 := by
  have hh := coeff_anti hp hu hm
  have ht := hs.tendsto_sum_nat
  unfold series at ht
  have hl := hh.alternating_series_le_tendsto ht 0
  have hr := hh.tendsto_le_alternating_series ht 0
  exact ⟨by simpa using hl,by simpa [coeff_zero] using hr⟩

private lemma next_sum (hp : 0 < d) (hs : HasSum (series d m) z) :
    ∃ y, HasSum (series d (m+2)) y ∧ z = 1-step d m*y := by
  have he : step d m ≠ 0 := by unfold step; positivity
  have ht := ((summable_nat_add_iff 1).mpr hs.summable).mul_left (-(step d m))⁻¹
  simp_rw [shift,inv_mul_cancel_left₀ (neg_ne_zero.mpr he)] at ht
  refine ⟨_,ht.hasSum,?_⟩
  rw [← hs.tsum_eq,hs.summable.tsum_eq_zero_add]
  simp_rw [shift,tsum_mul_left,show series d m 0 = 1 by rw [series,coeff_zero,pow_zero,one_mul]]
  ring

private lemma scale_term {B : Box} (hb : 0 < b) (h : Encl B z) (m : ℕ) :
    Encl (ratio B (a*a) (b*b*(m+1)*(m+2))) (step ((a:ℝ)/b) m*z) := by
  have hh := h.scale (a*a) (by positivity : 0 < b*b*(m+1)*(m+2))
  rw [show step ((a:ℝ)/b) m*z = z*↑(a*a:ℕ)/↑(b*b*(m+1)*(m+2):ℕ)
    by unfold step; push_cast; field_simp]
  exact hh

private lemma tail_ok (ha : 0 < a) (hb : 0 < b) (hu : (a:ℝ)/b ≤ 2.81) (j : ℕ)
    (hm : 2 ≤ m) (hs : HasSum (series ((a:ℝ)/b) m) z) :
    Encl (hornerTail a b m j) z := by
  have hp : 0 < (a:ℝ)/b := by positivity
  have hh := normalized hp hu hm hs
  induction j generalizing m z with
  | zero =>
    rw [hornerTail]
    simpa [Encl,Warm.val,S_pos.ne'] using hh
  | succ j ih =>
    obtain ⟨y,hy,rfl⟩ := next_sum hp hs
    have hm' : 2 ≤ m+2 := by omega
    have he := ih hm' hy (normalized hp hu hm' hy)
    exact Encl.one.sub (scale_term hb he m) (sub_nonneg.mp hh.1)

private lemma trig_ok (ha : 0 < a) (hb : 0 < b) (hu : (a:ℝ)/b ≤ 2.81)
    (hs : HasSum (series ((a:ℝ)/b) m) z) : Cover (trig a b m) z := by
  obtain ⟨y,hy,rfl⟩ := next_sum (by positivity) hs
  exact (Cover.diff Encl.one (scale_term hb (tail_ok ha hb hu 24 (by omega) hy) m)).clamp_ok

theorem cos_ok (ha : 0 < a) (hb : 0 < b) (hu : (a:ℝ)/b ≤ 2.81) :
    Cover (trig a b 0) (cos ((a:ℝ)/b)) := by
  apply trig_ok ha hb hu
  unfold series
  simpa only [coeff,zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,mul_div_assoc]
    using Real.hasSum_cos ((a:ℝ)/b)

theorem sinc_ok (ha : 0 < a) (hb : 0 < b) (hu : (a:ℝ)/b ≤ 2.81) :
    Cover (trig a b 1) (sin ((a:ℝ)/b)/((a:ℝ)/b)) := by
  apply trig_ok ha hb hu
  have hp : 0 < (a:ℝ)/b := by positivity
  apply ((Real.hasSum_sin ((a:ℝ)/b)).div_const ((a:ℝ)/b)).congr_fun
  intro n
  simp only [series,coeff,pow_succ,Nat.factorial_one,Nat.cast_one,mul_one,add_comm 1 (2*n)]
  field_simp

end
end HawkingRadiation.Uniform.ColdWall.Checker
