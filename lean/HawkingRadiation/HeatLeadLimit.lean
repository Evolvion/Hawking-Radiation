import HawkingRadiation.HeatResolventLaplace

/-! # Removing a constant-radius lead by the Wronskian

The full decaying solution need not be supplied with a bound on its
Neumann flux. The sign of UQ follows from decay, then |Q| ≤ 1 follows
from the equations. Evaluating the constant Wronskian at the truncation
radius proves convergence without a compactness argument for minimizers.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

structure Decaying (a : ℝ) (v U Q : ℝ → ℝ) (x : ℝ) : Prop where
  left : 0 < a
  energy : 0 < x
  speed : ∀ r, a < r → 0 ≤ v r
  cU : ContinuousOn U (Ici a)
  cQ : ContinuousOn Q (Ici a)
  dU : ∀ r, a < r → HasDerivAt U (-(v r * Q r / r^2)) r
  dQ : ∀ r, a < r → HasDerivAt Q (-(x * v r * r^2 * U r)) r
  start : Q a = 1
  decay : Tendsto U atTop (𝓝 0)

variable {a b x r : ℝ} {v u q u' q' : ℝ → ℝ}

theorem Lead.flux_le (h : Lead a b v u q x) (hr : r ∈ Icc a b) : q r ≤ 1 := by
  have hm : AntitoneOn q (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) h.cQ
    · rw [interior_Icc]
      exact fun _ hs => (h.dQ _ hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(h.dQ s hs).deriv]
      have h₀ := h.energy
      have h₁ := h.speed s hs
      have h₂ := h.field_pos (Ioo_subset_Icc_self hs)
      exact neg_nonpos.mpr (by positivity)
  exact (hm (left_mem_Icc.mpr h.order) hr hr.1).trans_eq h.start

namespace Decaying

variable (h : Decaying a v u q x)

include h

theorem product_anti : AntitoneOn (fun s => u s * q s) (Ici a) := by
  have hx := h.energy
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (h.cU.mul h.cQ)
  · rw [interior_Ici]
    exact fun s hs => ((h.dU s hs).mul (h.dQ s hs)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs
    rw [((h.dU s hs).mul (h.dQ s hs)).deriv]
    have hv := h.speed s hs
    have h₁ : 0 ≤ v s * q s ^ 2 / s ^ 2 := by positivity
    have h₂ : 0 ≤ x * v s * s ^ 2 * u s ^ 2 := by positivity
    simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁,h₂]

theorem product_nonneg (hr : a ≤ r) : 0 ≤ u r * q r := by
  by_contra! hn
  have hm : MonotoneOn (fun s => u s ^ 2) (Ici r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((h.cU.mono (Ici_subset_Ici.mpr hr)).pow 2)
    · rw [interior_Ici]
      exact fun s hs => ((h.dU s (hr.trans_lt hs)).pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs' : r < s := hs
      have h₁ := hr.trans_lt hs'
      have h₂ := (h.product_anti hr h₁.le hs'.le).trans hn.le
      rw [((h.dU s h₁).pow 2).deriv]
      have hp := mul_nonpos_of_nonneg_of_nonpos (h.speed s h₁) h₂
      simp only [div_eq_mul_inv]
      linarith only [mul_nonpos_of_nonpos_of_nonneg hp (inv_nonneg.mpr (sq_nonneg s))]
  have hh : u r ^ 2 ≤ 0^2 := ge_of_tendsto (h.decay.pow 2)
    ((eventually_ge_atTop r).mono fun _ hs => hm (mem_Ici.mpr le_rfl) hs hs)
  have he : u r = 0 := by nlinarith
  rw [he,zero_mul] at hn
  exact lt_irrefl _ hn

theorem flux_le (hr : a ≤ r) : |q r| ≤ 1 := by
  have hm : AntitoneOn (fun s => q s ^ 2) (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) (h.cQ.pow 2)
    · rw [interior_Ici]
      exact fun s hs => ((h.dQ s hs).pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      have hs' : a < s := hs
      rw [((h.dQ s hs').pow 2).deriv]
      have hx := h.energy
      have hv := h.speed s hs'
      norm_num
      linarith only [mul_nonneg (show 0 ≤ x*v s*s^2 by positivity) (h.product_nonneg hs'.le)]
  have he := hm (mem_Ici.mpr le_rfl) hr hr
  simp only [h.start] at he
  exact abs_le.mpr (abs_le_of_sq_le_sq' he (by norm_num))

/-- A signed comparison, with no energy derivatives or asymptotic
expansion of the outgoing solution. -/
theorem wronskian (hp : Lead a b v u' q' x) :
    u a - u' a = u b * q' b - u' b * q b := by
  let W := fun r => u r*q' r - u' r*q r
  have hc : ContinuousOn W (Icc a b) :=
    ((h.cU.mono Icc_subset_Ici_self).mul hp.cQ).sub (hp.cU.mul (h.cQ.mono Icc_subset_Ici_self))
  have hd : ∀ r ∈ Ioo a b, HasDerivAt W 0 r := by
    intro r hr
    apply (((h.dU r hr.1).fun_mul (hp.dQ r hr)).fun_sub
      ((hp.dU r hr).fun_mul (h.dQ r hr.1))).congr_deriv
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.order hc
    (f' := fun _ => 0) hd intervalIntegrable_const
  simp only [W, intervalIntegral.integral_zero, hp.start,h.start,mul_one] at he
  exact sub_eq_zero.mp he.symm |>.symm

theorem lead_error (hp : Lead a b v u' q' x) :
    |u a - u' a| ≤ |u b| + 1/(sqrt x * b^2) := by
  have hb := right_mem_Icc.mpr hp.order
  rw [h.wronskian hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (hp.flux_pos hb),abs_of_pos (hp.field_pos hb)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hp.flux_le hb))
    ((mul_le_of_le_one_right (hp.field_pos hb).le (h.flux_le hp.order)).trans
      ((hp.diagonal_le hb).trans' (by
        rw [le_div_iff₀ (hp.flux_pos hb)]
        exact mul_le_of_le_one_right (hp.field_pos hb).le (hp.flux_le hb))))

theorem lead_limit {B : ℕ → ℝ} {U Q : ℕ → ℝ → ℝ}
    (hB : Tendsto B atTop atTop) (hp : ∀ n, Lead a (B n) v (U n) (Q n) x) :
    Tendsto (fun n => U n a) atTop (𝓝 (u a)) := by
  have hu : Tendsto (fun n => |u (B n)|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (h.decay.comp hB).abs
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hB).const_mul_atTop (sqrt_pos.mpr h.energy))
  rw [tendsto_iff_dist_tendsto_zero]
  have hw := hu.add hv
  rw [zero_add] at hw
  refine tendsto_const_nhds.squeeze hw (fun _ => dist_nonneg) ?_
  intro n
  dsimp only
  rw [dist_comm,Real.dist_eq]
  exact h.lead_error (hp n)

end Decaying

/-- The diagonal of the full resolvent under the same pointwise
existence hypothesis on finite leads. -/
theorem Decaying.wall_le (h : Decaying a v u q x) {B : ℕ → ℝ} {U Q : ℕ → ℝ → ℝ}
    (hB : Tendsto B atTop atTop) (hp : ∀ n, Lead a (B n) v (U n) (Q n) x) :
    u a ≤ 1/(sqrt x * a^2) :=
  le_of_tendsto (h.lead_limit hB hp) (Eventually.of_forall fun n => (hp n).wall_le)

/-- The only spectral input is the diagonal Laplace representation
by the normalized decaying boundary problem. -/
def Represents (a : ℝ) (v K : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → ∃ u q, Decaying a v u q x ∧ u a = laplace K x

/-- Linear interpolation between the two speeds on each finite interval
and the full resolvent representation imply pointwise heat ordering. -/
theorem half_line_heat_order {w K₁ K₂ : ℝ → ℝ} {B : ℕ → ℝ}
    {U Q : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hB : Tendsto B atTop atTop) (hp : ∀ n, Path a (B n) v w (U n) (Q n))
    (h₁ : Represents a v K₁) (h₂ : Represents a (fun r => v r + w r) K₂)
    (hi : Transformable K₁) (hj : Transformable K₂)
    (hc : ContinuousOn K₁ (Ioi 0)) (hd : ContinuousOn K₂ (Ioi 0))
    {t : ℝ} (ht : 0 < t) : K₁ t ≤ K₂ t := by
  apply heat_order hi hj hc hd _ ht
  apply resolvent_limit (a := fun _ => a) (b := B) (v := fun _ => v) (w := fun _ => w)
    (U := U) (Q := Q) hp
  · intro y hy
    obtain ⟨u,q,h,he⟩ := h₁ y hy
    rw [← he]
    apply h.lead_limit (U := fun n r => U n 0 r y) (Q := fun n r => Q n 0 r y) hB
    intro n
    have hu := (hp n).solutions 0 ⟨le_rfl,zero_le_one⟩ y hy
    unfold blend at hu
    simpa using hu
  · intro y hy
    obtain ⟨u,q,h,he⟩ := h₂ y hy
    rw [← he]
    apply h.lead_limit (U := fun n r => U n 1 r y) (Q := fun n r => Q n 1 r y) hB
    intro n
    have hu := (hp n).solutions 1 ⟨zero_le_one,le_rfl⟩ y hy
    unfold blend at hu
    simpa using hu

end HawkingRadiation.Heat
