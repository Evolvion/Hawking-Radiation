import HawkingRadiation.EndpointCompare
import HawkingRadiation.LowerLimit
import HawkingRadiation.Optimum

/-! # The finite-radius support correction

The two lapse evaluations may converge at arbitrary rates. The cap estimate
comes from the field equations, so no separate profile limit is required.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ l A : ℝ}

private theorem t_pos (hτ : ∀ n, (e n).τ = 4*π*t n) (n : ℕ) : 0 < t n := by
  have hp := (e n).temperature.1
  rw [hτ n] at hp
  exact pos_of_mul_pos_right hp (by positivity)

/-- Keep both nonnegative contributions before taking the lower limit.
The trial score at the clipped charge can only be smaller than the maximum,
so its defect controls the defect of the maximizing score as well. -/
theorem endpoint_defect_lower (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hA : 0 < A)
    (ht : Tendsto t atTop (𝓝 0)) (hτ : ∀ n, (e n).τ = 4*π*t n)
    (ha : Tendsto (fun n => (e n).A (1+t n)) atTop (𝓝 A))
    (hd : Tendsto (fun n => (e n).A (101/100)) atTop (𝓝 A)) :
    Lower (fun n =>
      (slack l ((e n).Mg ρ) ((e n).A (101/100)) + (e n).τ/(2*(e n).A (101/100))
        - (e n).innerCost (1+t n)/3 -
        (log ((e n).Mg ρ) - (e n).score l (101/100) ((e n).Z (101/100)))) / t n) 0 := by
  let b := fun n => (4*π + 4*t n*(4*π+7))/(e n).A (1+t n)
  have hb : Tendsto b atTop (𝓝 (4*π/A)) := by
    simpa [b, Pi.div_def] using (((ht.const_mul 4).mul_const (4*π+7)).const_add (4*π)).div ha hA.ne'
  let z := fun n => 4*π/(2*(e n).A (101/100)) - b n/2 - t n*(b n)^2/2
  have hz : Tendsto z atTop (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := 4*π)).div (hd.const_mul 2) (by positivity)
    have hv := (hu.sub (hb.div_const 2)).sub ((ht.mul (hb.pow 2)).div_const 2)
    rw [show 4*π/(2*A) - 4*π/A/2 - 0*(4*π/A)^2/2 = 0 by ring] at hv
    exact hv
  apply (Lower.of_tendsto hz).mono
  filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1/100 by norm_num)] with n hn
  have hp := t_pos hτ n
  have h := (e n).endpoint_defect (ρ := ρ) hl (show 1 < 1+t n by linarith) (by linarith)
  have he : (e n).allowance (1+t n) / (e n).A (1+t n) = t n * b n := by
    unfold Exterior.allowance b
    rw [hτ n]
    ring
  rw [he] at h
  apply (le_div_iff₀ hp).mpr
  rw [hτ n, show 4*π*t n/(2*(e n).A (101/100)) =
    4*π/(2*(e n).A (101/100))*t n by ring]
  unfold z
  linarith only [h]

theorem endpoint_lower_of_lapse (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hA : 0 < A) (hρ : 60 ≤ ρ)
    (ht : Tendsto t atTop (𝓝 0)) (hτ : ∀ n, (e n).τ = 4*π*t n)
    (ha : Tendsto (fun n => (e n).A (1+t n)) atTop (𝓝 A))
    (hd : Tendsto (fun n => (e n).A (101/100)) atTop (𝓝 A)) :
    Lower (fun n =>
      (slack l ((e n).Mg ρ) ((e n).A (101/100)) + (e n).τ/(2*(e n).A (101/100))) / t n) 0 := by
  apply (endpoint_defect_lower (ρ := ρ) hl hA ht hτ ha hd).mono
  filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1/100 by norm_num)] with n hn
  have hp := t_pos hτ n
  apply div_le_div_of_nonneg_right _ hp.le
  have hc := (e n).innerCost_nonneg (show 1 < 1+t n by linarith) (by linarith)
  linarith only [hc, (e n).endpoint_score hl hρ]

/-- At the optimizing slope the finite endpoint slack is at least −o(t).
This requires neither convergence nor an a priori bound on the outer mass. -/
theorem endpoint_lower (hρ : 60 ≤ ρ)
    (ht : Tendsto t atTop (𝓝 0)) (hτ : ∀ n, (e n).τ = 4*π*t n)
    (ha : Tendsto (fun n => (e n).A (1+t n)) atTop (𝓝 AStar))
    (hd : Tendsto (fun n => (e n).A (101/100)) atTop (𝓝 AStar)) :
    Lower (fun n =>
      (slack lStar ((e n).Mg ρ) ((e n).A (101/100)) + (e n).τ/(2*(e n).A (101/100))) / t n) 0 :=
  endpoint_lower_of_lapse lStar_mem AStar_pos hρ ht hτ ha hd

end HawkingRadiation
