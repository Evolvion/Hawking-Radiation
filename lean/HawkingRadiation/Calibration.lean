import HawkingRadiation.Admissible
import HawkingRadiation.Envelope
import HawkingRadiation.SupportIntegrals

/-! # The calibration and its three derivatives

At r the optimisation variable is w = r²q. Differentiating first in w
separates the true-pressure branch into a term with the supporting
polynomial and a term with the one-sided optimality condition.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Exterior

open Support

variable (e : Exterior) {l r w d : ℝ}

def score (l r w : ℝ) : ℝ := log (e.L r w) + l * log (e.A r) - K l (e.c r w)

/-- Partial derivative in w. -/
def marginal (l r w : ℝ) : ℝ :=
  (1 - kappa l (e.c r w) * (e.x r w - 2 * e.c r w)) / (r * e.L r w)

/-- Derivative at fixed w. -/
def drift (l r w : ℝ) : ℝ :=
  (1 + 2 * kappa l (e.c r w) * e.c r w) / e.L r w * (2 * e.E r - w / r ^ 2)
  + l * e.U r / r

theorem score_partial (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) :
    HasDerivAt (e.score l r) (e.marginal l r w) w := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  have hd : HasDerivAt (e.L r) (1/r) w := ((hasDerivAt_id' w).div_const r).const_add _
  have dc := (hasDerivAt_id' w).fun_div (hd.fun_pow 2) (pow_ne_zero 2 hL.ne')
  have dK := (hasDerivAt_K hl (e.c_mem hr.le hw)).comp w dc
  have h := ((hd.log hL.ne').add_const (l * log (e.A r))).sub dK
  convert h using 1
  · rfl
  unfold marginal c x
  field_simp
  ring

theorem score_path (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) {p : ℝ → ℝ} (hw : p r ∈ Icc 0 (e.Z r)) (hp : HasDerivAt p d r) :
    HasDerivAt (fun s => e.score l s (p s))
      (e.drift l r (p r) + e.marginal l r (p r) * d) r := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  have hA := e.A_pos hr.le
  have hd : HasDerivAt (fun s => e.L s (p s))
      (2 * e.E r + (d * r - p r * 1) / r ^ 2) r :=
    (e.dM hr).fun_add (hp.fun_div (hasDerivAt_id' r) hr0.ne')
  have dc := hp.fun_div (hd.fun_pow 2) (pow_ne_zero 2 hL.ne')
  have dK := (hasDerivAt_K hl (e.c_mem hr.le hw)).comp r dc
  have h := ((hd.log hL.ne').add (((e.dA hr).log hA.ne').const_mul l)).sub dK
  convert h using 1
  · rfl
  unfold drift marginal c x U
  field_simp
  ring

theorem drift_nonneg (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) : 0 ≤ e.drift l r w := by
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < l := by linarith [hl.1]
  have hc := e.c_mem hr.le hw
  have hc0 := hc.1
  have hk : 0 < kappa l (e.c r w) := by linarith [(kappa_bounds hl hc).1]
  have hL := e.L_pos hr.le hw.1
  have hU := e.U_nonneg hr
  have hg := e.mass_gain hr hw
  unfold drift
  positivity

theorem fixed_branch (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) :
    ∃ d, HasDerivAt (fun s => e.score l s w) d r ∧ 0 ≤ d := by
  have h := e.score_path hl hr hw (hasDerivAt_const r w)
  exact ⟨_, h, by simpa using e.drift_nonneg hl hr hw⟩

theorem cap_branch (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : e.cap r ∈ Icc 0 (e.Z r)) (hm : 0 ≤ e.marginal l r (e.cap r)) :
    ∃ d, HasDerivAt (fun s => e.score l s (e.cap s)) d r ∧ 0 ≤ d := by
  refine ⟨_, e.score_path hl hr hw (e.dcap hr),
    add_nonneg (e.drift_nonneg hl hr hw) (mul_nonneg hm ?_)⟩
  exact div_nonneg (mul_nonneg (e.u_bounds hr.le).1 (e.mass_gain hr hw)) (sqrt_nonneg _)

private theorem pressure_identity (x c k f Q l : ℝ) (hx : 0 < x)
    (hf : f = 1 - 1 / x + Q) (hc : Q = c / x ^ 2) :
    (1 + 2*k*c)*x*2*f + (1 - k*(x-2*c))*x*(1-5*f-Q) + l =
      k * D x c - N x c + l := by
  rw [hf, hc, D, N]
  field_simp
  ring

theorem true_coordinates (hr : 1 < r) (hw : e.W r ∈ Icc 0 (e.Z r)) :
    e.f r = 1 - 1 / e.x r (e.W r) + e.Q r ∧
    e.Q r = e.c r (e.W r) / e.x r (e.W r) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  unfold c x
  constructor
  · rw [one_div, inv_div]
    unfold L M W
    field_simp
    ring
  · field_simp
    unfold W
    ring

/-- Identity along the actual stress profile. The factor 2r in the
second term comes from using w, rather than q, for the partial derivative. -/
theorem score_pressure (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : e.W r ∈ Icc 0 (e.Z r)) :
    HasDerivAt (fun s => e.score l s (e.W s))
      ((kappa l (e.c r (e.W r)) * D (e.x r (e.W r)) (e.c r (e.W r))
        - N (e.x r (e.W r)) (e.c r (e.W r)) + l) * e.U r / r +
        e.marginal l r (e.W r) * (2 * r * e.V r)) r := by
  have hr0 : 0 < r := by linarith
  have hL := e.L_pos hr.le hw.1
  have hq : 2 * e.E r - e.W r / r ^ 2 = 2 * e.f r * e.U r := by
    rw [W, mul_div_cancel_left₀ _ (sq_pos_of_pos hr0).ne', Q, mul_assoc, e.fU hr]
    ring
  obtain ⟨hf, hc⟩ := e.true_coordinates hr hw
  have hx : 0 < e.x r (e.W r) := div_pos hr0 hL
  have h := pressure_identity _ _ (kappa l (e.c r (e.W r))) _ _ l hx hf hc
  convert e.score_path hl hr hw (e.dW hr) using 1
  rw [← h, drift, hq]
  unfold marginal x
  field_simp
  ring

theorem pressure_branch (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : e.W r ∈ Icc 0 (e.Z r)) (hm : 0 ≤ e.marginal l r (e.W r)) :
    ∃ d, HasDerivAt (fun s => e.score l s (e.W s)) d r ∧ 0 ≤ d := by
  have hs := supporting hl (e.c_mem hr.le hw) (e.x_lower hr.le hw)
  have hr0 : 0 < r := by linarith
  have hU := e.U_nonneg hr
  have hV := e.V_nonneg hr.le
  exact ⟨_, e.score_pressure hl hr hw, by positivity⟩

end HawkingRadiation.Exterior
