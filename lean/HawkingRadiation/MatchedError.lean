import HawkingRadiation.ReferenceWaveInnerNear
import HawkingRadiation.MatchedProblems

/-! # A quadratic residual from the scattering denominator -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

/-- The two frequency ranges have separate bounds. The high-frequency
estimate uses only the flux ceiling on the physical spectrum. -/
def low (B F L C : ℝ) := C + (B*(C+L)+F)*(C+L)
def high (B L x : ℝ) := (B+2)*x^2 + L*x

theorem spectrum_error {B F L C S g σ : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hk : 0 < k)
    (hs : 0 < σ) (hD : D ∈ Ioc (0:ℝ) B) (hN : N ∈ Ioc (0:ℝ) 2)
    (hn : |N-1| ≤ F*t) (hd : D-N = D*g)
    (hL : |S| ≤ L*t) (hC : 0 ≤ C)
    (he : k*t ≤ σ → |g-S| ≤ C*t^2) :
    |D-N-S| ≤ (low B F L C + high B L (k/σ))*t^2 := by
  have hb := hD.1.trans_le hD.2
  have hf := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hn) ht
  have hl := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hL) ht
  rcases le_total (k*t) σ with hc|hc
  · have hh := he hc
    have hg : |g| ≤ (C+L)*t := by
      have ha := (abs_sub_abs_le_abs_sub g S).trans hh
      linarith only [ha,hL,mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) hC]
    have hm : |D-1| ≤ (B*(C+L)+F)*t := by
      apply (abs_sub_le D N 1).trans
      rw [hd,abs_mul,abs_of_pos hD.1]
      exact (add_le_add (mul_le_mul hD.2 hg (abs_nonneg _) hb.le) hn).trans_eq (by ring)
    rw [hd,show D*g-S = (g-S)+(D-1)*g by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    have hu := mul_le_mul hm hg (abs_nonneg _) ((abs_nonneg _).trans hm)
    have hv : 0 ≤ high B L (k/σ)*t^2 := by unfold high; positivity
    unfold low
    linarith only [hh,hu,hv]
  have hx : 1 ≤ k/σ*t := by rw [div_mul_eq_mul_div,one_le_div hs]; exact hc
  have hu : |D-N| ≤ B+2 := (abs_sub ..).trans (by
    rw [abs_of_pos hD.1,abs_of_pos hN.1]; exact add_le_add hD.2 hN.2)
  apply (abs_sub ..).trans
  have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hx (n:=2))
    (show 0 ≤ B+2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ L*t by positivity)
  have h₃ : 0 ≤ low B F L C*t^2 := by unfold low; positivity
  unfold high
  linarith only [h₁,h₂,h₃,hL,hu]

def linearSize (σ k : ℝ) := 2*π*k/σ + Inner.c₀ σ k

theorem tame_linearSize (σ : ℝ) : Tame (linearSize σ) := by
  unfold linearSize Inner.c₀
  repeat' first | exact Tame.const _ | exact Tame.var | apply Tame.pow |
    apply Tame.mul | apply Tame.add

theorem correction_bound {A u σ : ℝ} (ha : 0 < σ) (hA : σ ≤ A) (hu : |u| ≤ 14/σ)
    (hk : 0 < k) (ht : 0 < t) (ht' : t ≤ 1) :
    |t*(loss k/A) + Inner.drift A u k*t^2*log (1/t)| ≤ linearSize σ k*t := by
  have hx : |t*(loss k/A)| ≤ 2*π*k/σ*t := by
    have hh : 0 < loss k := by rw [loss_eq hk]; have := Spectrum.b_pos hk; positivity
    have hy : loss k ≤ 2*π*k := by
      rw [loss_eq hk]
      linarith only [mul_lt_mul_of_pos_left (Spectrum.b_lt_half hk) pi_pos]
    have hp := ha.trans_le hA
    rw [abs_of_pos (by positivity),mul_comm t]
    exact mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hy ha hA) ht.le
  have hv : |Inner.drift A u k*t^2*log (1/t)| ≤ Inner.c₀ σ k*t := by
    have hl := log_nonneg ((one_le_div ht).mpr ht')
    have hl' : log (1/t) ≤ 1/t := (log_le_sub_one_of_pos (by positivity)).trans
      (sub_le_self _ zero_le_one)
    rw [abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos ht),abs_of_nonneg hl]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (Inner.drift_bound ha hA hu k)
      (sq_nonneg _)) hl' hl (by unfold Inner.c₀; positivity)).trans_eq (by field_simp)
  exact (abs_add_le ..).trans ((add_le_add hx hv).trans_eq (by rw [linearSize,add_mul]))

end HawkingRadiation.Matched
