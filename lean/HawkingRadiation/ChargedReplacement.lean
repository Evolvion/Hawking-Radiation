import HawkingRadiation.ChargedInner

/-! # Uniform denominator bounds for the charged family -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut ReferenceWave.Inner

def leadingBound (α k : ℝ) := denomC α k + 2*π*k/α + c₀ α k

def coreBound (α F k : ℝ) :=
  denomC α k + (41472*leadingBound α k+F)*leadingBound α k + largeC α k

variable {e : Exterior} {k t α δ r s N D F : ℝ}

theorem denom_nonneg (ha : 0 < α) (hk : 0 < k) : 0 ≤ denomC α k := by
  unfold denomC integratedC c₂ c₁ c₀ farC slow fast denomError diskBound C
    wallBound phaseC coreC middleC
  positivity

theorem leading_nonneg (ha : 0 < α) (hk : 0 < k) : 0 ≤ leadingBound α k := by
  have hh := denom_nonneg ha hk
  unfold leadingBound c₀
  positivity

theorem linear_denom (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k)
    (hc : k*t ≤ 1/144) (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2) :
    |1-w.d| ≤ leadingBound α k*t := by
  have ht := h.time
  have ha := h.positive
  have hm := denom w h hk hc ht' hN
  have hs := ht'.trans h.unit
  have hu : |t*(loss k/e.A 1)| ≤ 2*π*k/α*t := by
    have hh : 0 < loss k := by rw [loss_eq hk]; have := Spectrum.b_pos hk; positivity
    have hx : loss k ≤ 2*π*k := by
      rw [loss_eq hk]
      linarith only [mul_lt_mul_of_pos_left (Spectrum.b_lt_half hk) pi_pos]
    have hA := ha.trans_le h.floor
    rw [abs_of_pos (by positivity),mul_comm t]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hx ha h.floor) ht.le
  have hv : |drift (e.A 1) (shift e t δ) k*t^2*log (1/t)| ≤ c₀ α k*t := by
    have hl := log_nonneg ((one_le_div ht).mpr hs)
    have hl' : log (1/t) ≤ 1/t := (log_le_sub_one_of_pos (by positivity)).trans
      (sub_le_self _ zero_le_one)
    rw [abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos ht),abs_of_nonneg hl]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (drift_bound ha h.floor h.shift_bound k)
      (sq_nonneg _)) hl' hl (by unfold c₀; positivity)).trans_eq (by field_simp)
  have he := mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) (denom_nonneg ha hk)
  rw [leadingBound,abs_le]
  constructor <;> linarith only [he,(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hm).1,(abs_le.mp hm).2]

theorem replacement (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k)
    (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2) (hn : |N-1| ≤ F*t) :
    |D-N - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      coreBound α F k*t^2 := by
  have ht := h.time
  have ha := h.positive
  have hl := leading_nonneg ha hk
  have hd := denom_nonneg ha hk
  have hf := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hn) ht
  rcases le_total (k*t) (1/144) with hc|hc
  · have hh := linear_denom w h hk hc ht' hN
    have hu := w.difference h hk hN
    rw [← mul_div_assoc,div_left_inj' ht.ne'] at hu
    have hv := w.power h hk hN
    have hm : |D-1| ≤ (41472*leadingBound α k+F)*t := by
      apply (abs_sub_le D N 1).trans
      rw [hu,abs_mul,abs_of_pos hv.1]
      exact (add_le_add (mul_le_mul hv.2 hh (abs_nonneg _) (by norm_num)) hn).trans_eq (by ring)
    have he : |(D-N)-(1-w.d)| ≤ (41472*leadingBound α k+F)*leadingBound α k*t^2 := by
      rw [hu,show D*(1-w.d)-(1-w.d) = (D-1)*(1-w.d) by ring,abs_mul]
      exact (mul_le_mul hm hh (abs_nonneg _) ((abs_nonneg _).trans hm)).trans_eq (by ring)
    have hi := denom w h hk hc ht' hN
    have hz : 0 ≤ largeC α k := by unfold largeC c₀; positivity
    rw [coreBound,abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
      (abs_le.mp hi).1,(abs_le.mp hi).2,mul_nonneg hz (sq_nonneg t)]
  exact (large w h hk hc ht' hN).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

theorem tame_integrated (α : ℝ) : Tame (integratedC α) := by
  have K := Tame.var
  have H := K.pow 2
  have Z := Tame.const
  have hc₀ : Tame (c₀ α) := ((Z _).mul H).mul (Z _)
  have hc₂ : Tame (c₂ α) := by
    refine (Z _).mul ((Z _).mul (Tame.add (Tame.add ?_ ?_) ?_))
    · exact (Z _).mul (((Z _).mul K).pow 2)
    · exact ((Z _).mul (((Z _).mul H).add (K.mul (Z _)))).mul (((Z _).mul K).add K)
    · exact (K.mul (Z _)).mul (((Z _).mul H).add (K.mul (Z _)))
  have hc₁ : Tame (c₁ α) := by
    have hs : Tame (fun k => slow (1/α) (14/α) (coreC α*k) (phaseC α*k^2) k) :=
      ((((Z _).mul H).mul (((Z _).mul K).add K)).add ((((Z _).mul H).mul (Z _)).mul (Z _)) |>.add
        (((Z _).mul H).mul (((Z _).mul K).add K))).add ((((Z _).mul K).mul (Z _)).mul H)
    exact (Z _).mul (((Z _).mul hs).add (((Z _).mul H).mul (Z _)))
  have hf : Tame (farC α) :=
    (Z _).mul ((Z _).add ((Z _).mul (((Z _).mul H).add (K.mul (Z _)))))
  exact (((((Z _).mul hc₂).add hc₁).add hf).add
    (((Z _).mul H).mul (Z _))).add (hc₀.mul (Z _))

theorem tame_core {f : ℝ → ℝ} (hf' : Tame f) (α : ℝ) :
    Tame (fun k => coreBound α (f k) k) := by
  have K := Tame.var
  have H := K.pow 2
  have Z := Tame.const
  have hc₀ : Tame (c₀ α) := ((Z _).mul H).mul (Z _)
  have hi := tame_integrated α
  have hd : Tame (denomC α) := hi.add ((Z _).mul H)
  have hl : Tame (leadingBound α) := (hd.add (((Z _).mul K).div α)).add hc₀
  have hu := hd.add ((((Z 41472).mul hl).add hf').mul hl)
  have hv : Tame (largeC α) := (((Z _).mul (((Z _).mul K).pow 2)).add
    ((((Z _).mul K).div α).mul ((Z _).mul K))).add (hc₀.mul ((Z _).mul K))
  exact hu.add hv

end HawkingRadiation.Charged
