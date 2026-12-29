import HawkingRadiation.PerturbedSupportGap

/-! # Differentiating a two-sided perturbation of the calibrated score -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Exterior

open Support

variable (e : Exterior) {l δ r w d : ℝ}

def perturbed (l δ r w : ℝ) :=
  e.score l r w + δ * (log (e.A r) + G l (e.c r w)) + 1000000 * δ^2 * log (e.A r)

theorem perturbed_form :
    e.perturbed l δ = fun r w =>
      log (e.L r w) + adjusted l δ * log (e.A r) - adjustedK l δ (e.c r w) := by
  funext r w
  unfold perturbed score adjusted adjustedK
  ring

/-- Partial derivative in w. -/
def perturbedMarginal (l δ r w : ℝ) : ℝ :=
  (1 - adjustedSlope l δ (e.c r w) * (e.x r w - 2 * e.c r w)) / (r * e.L r w)

/-- Derivative at fixed w. -/
def perturbedDrift (l δ r w : ℝ) : ℝ :=
  (1 + 2 * adjustedSlope l δ (e.c r w) * e.c r w) / e.L r w * (2 * e.E r - w / r ^ 2)
  + adjusted l δ * e.U r / r

theorem perturbed_partial (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) :
    HasDerivAt (e.perturbed l δ r) (e.perturbedMarginal l δ r w) w := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  have hd : HasDerivAt (e.L r) (1/r) w := ((hasDerivAt_id' w).div_const r).const_add _
  have dc := (hasDerivAt_id' w).fun_div (hd.fun_pow 2) (pow_ne_zero 2 hL.ne')
  have dK := (dAdjustedK (δ:=δ) hl (e.c_mem hr.le hw)).comp w dc
  have h := ((hd.log hL.ne').add_const (adjusted l δ * log (e.A r))).sub dK
  rw [e.perturbed_form]
  convert h using 1
  · rfl
  unfold perturbedMarginal c x
  field_simp
  ring

theorem perturbed_path (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) {p : ℝ → ℝ} (hw : p r ∈ Icc 0 (e.Z r)) (hp : HasDerivAt p d r) :
    HasDerivAt (fun s => e.perturbed l δ s (p s))
      (e.perturbedDrift l δ r (p r) + e.perturbedMarginal l δ r (p r) * d) r := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  have hA := e.A_pos hr.le
  have hd : HasDerivAt (fun s => e.L s (p s))
      (2 * e.E r + (d * r - p r * 1) / r ^ 2) r :=
    (e.dM hr).fun_add (hp.fun_div (hasDerivAt_id' r) hr0.ne')
  have dc := hp.fun_div (hd.fun_pow 2) (pow_ne_zero 2 hL.ne')
  have dK := (dAdjustedK (δ:=δ) hl (e.c_mem hr.le hw)).comp r dc
  have h := ((hd.log hL.ne').add (((e.dA hr).log hA.ne').const_mul (adjusted l δ))).sub dK
  rw [e.perturbed_form]
  convert h using 1
  · rfl
  unfold perturbedDrift perturbedMarginal c x U
  field_simp
  ring

private theorem perturbed_identity (x c k f Q l : ℝ) (hx : 0 < x)
    (hf : f = 1 - 1 / x + Q) (hc : Q = c / x ^ 2) :
    (1 + 2*k*c)*x*2*f + (1 - k*(x-2*c))*x*(1-5*f-Q) + l =
      k * D x c - N x c + l := by
  rw [hf, hc, D, N]
  field_simp
  ring

/-- Identity along the actual stress profile. The factor 2r in the
second term comes from using w, rather than q, for the partial derivative. -/
theorem perturbed_pressure (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : e.W r ∈ Icc 0 (e.Z r)) :
    HasDerivAt (fun s => e.perturbed l δ s (e.W s))
      ((adjustedSlope l δ (e.c r (e.W r)) * D (e.x r (e.W r)) (e.c r (e.W r))
        - N (e.x r (e.W r)) (e.c r (e.W r)) + adjusted l δ) * e.U r / r +
        e.perturbedMarginal l δ r (e.W r) * (2 * r * e.V r)) r := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  have hq : 2 * e.E r - e.W r / r ^ 2 = 2 * e.f r * e.U r := by
    rw [W, mul_div_cancel_left₀ _ (sq_pos_of_pos hr0).ne', Q, mul_assoc, e.fU hr]
    ring
  obtain ⟨hf, hc⟩ := e.true_coordinates hr hw
  have hx : 0 < e.x r (e.W r) := div_pos hr0 hL
  have h := perturbed_identity _ _ (adjustedSlope l δ (e.c r (e.W r))) _ _ (adjusted l δ) hx hf hc
  convert e.perturbed_path (δ:=δ) hl hr hw (e.dW hr) using 1
  rw [← h, perturbedDrift, hq]
  unfold perturbedMarginal x
  field_simp
  ring

theorem perturbedDrift_nonneg (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000)
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) : 0 ≤ e.perturbedDrift l δ r w := by
  have hr₀ : 0 < r := by linarith
  have ha := adjusted_pos hl hd
  have hc := e.c_mem hr.le hw
  have hc₀ := hc.1
  have hk : 0 < adjustedSlope l δ (e.c r w) := by linarith [adjustedSlope_lower hl hd hc]
  have hL := e.L_pos hr.le hw.1
  have hU := e.U_nonneg hr
  have hg := e.mass_gain hr hw
  unfold perturbedDrift
  positivity

end HawkingRadiation.Exterior
