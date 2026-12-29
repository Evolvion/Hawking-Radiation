import HawkingRadiation.PackClaim
import HawkingRadiation.WaveCertWindow

/-! # Rational rounding bounds for the accumulated integrals -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set MeasureTheory Real WaveCert HawkingRadiation.Uniform

def TestCase.start : TestCase → ℤ
  | .endpoint => 2^50
  | .power _ _ => 2^43

def TestCase.stop : TestCase → ℤ
  | .endpoint => Bin.topIndex 1 42
  | .power s _ => Bin.topIndex s.temperature s.cutoff

abbrev Full (d : TestCase) := Segment d d.start d.stop

def raw (z : ℤ) := (z:ℚ) / 2^288

theorem raw_sub (z w : ℤ) : raw (z-w) = raw z - raw w := by
  rw [raw,raw,raw,Int.cast_sub,sub_div]

def rounded (c l u : ℚ) : Bool :=
  let v := c*Planck.p
  let w := c*(Planck.p*(1+1/10^20))
  decide (l ≤ v ∧ v ≤ u ∧ l ≤ w ∧ w ≤ u)

theorem rounded_ok {c l u : ℚ} (h : rounded c l u) :
    (c:ℝ)*π ∈ Icc (l:ℝ) (u:ℝ) := by
  simp only [rounded,decide_eq_true_eq] at h
  have h₁ := (Rat.cast_le (K := ℝ)).mpr h.1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr h.2.1
  have h₃ := (Rat.cast_le (K := ℝ)).mpr h.2.2.1
  have h₄ := (Rat.cast_le (K := ℝ)).mpr h.2.2.2
  push_cast at h₁ h₂ h₃ h₄
  have hl := (le_div_iff₀ Planck.p_pos).mp Planck.scale_bounds.1
  have hu := (div_le_iff₀ Planck.p_pos).mp Planck.scale_bounds.2
  rw [one_mul] at hl
  rw [mul_comm] at hu
  rcases le_total 0 (c:ℝ) with hc|hc
  · exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hu hc).trans h₄⟩
  exact ⟨h₃.trans (mul_le_mul_of_nonpos_left hu hc),(mul_le_mul_of_nonpos_left hl hc).trans h₂⟩

namespace Sample

def upper (s : Sample) : ℝ := (Bin.topIndex s.temperature s.cutoff:ℝ)/2^64

theorem temp_bounds (s : Sample) : s.temperature ∈ Icc (0.056:ℚ) 1 := by
  cases s <;> decide +kernel

theorem top_bounds (s : Sample) : s.cutoff ∈ Set.Icc (32:ℕ) 42 := by
  cases s <;> decide

theorem upper_bounds (s : Sample) :
    s.upper/horizonScale s.model - s.cutoff ∈ Icc (0:ℝ) (1/10^14) := by
  rw [show s.upper/horizonScale s.model =
    (Bin.topIndex s.temperature s.cutoff:ℝ)/(2^64*horizonScale s.model) by unfold upper; ring]
  exact Bin.topIndex_bound s.temp_bounds s.top_bounds s.scale

def partialPower (s : Sample) (ref : Bool) :=
  ∫ k in Ioc ((1/2^21)/horizonScale s.model) (s.upper/horizonScale s.model),
    density (s.target ref) k

theorem estimate (s : Sample) (ref : Bool) (a : Full (.power s ref)) :
    |s.partialPower ref - (raw a.total:ℝ)/horizonScale s.model| ≤ perPower+43*flatPower := by
  have hh : Total (density (s.target ref)) (horizonScale (s.target ref)) perPower flatPower
      (2^43) (Bin.topIndex s.temperature s.cutoff) (raw a.total) := a.certified
  have he : horizonScale (s.target ref) = horizonScale s.model := by
    cases ref
    · rfl
    exact s.charged_scale
  rw [he] at hh
  have hp := hh.bound (horizonScale_pos _) (Bin.topIndex_high s.temp_bounds s.top_bounds s.scale)
    (by norm_num [perPower]) (by norm_num [flatPower])
  have hv : ((↑((2:ℤ)^43):ℝ)/(2^64*horizonScale s.model)) =
      (1/2^21)/horizonScale s.model := by push_cast; ring
  rw [hv,show (Bin.topIndex s.temperature s.cutoff:ℝ)/(2^64*horizonScale s.model) =
      s.upper/horizonScale s.model by unfold upper; ring] at hp
  exact hp

end Sample

end HawkingRadiation.Pack
