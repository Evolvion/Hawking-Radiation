import HawkingRadiation.LayerProfile

/-! # The radial equations on the layer

The identities are proved in an arbitrary parameter. Taking that parameter
to be the charge gives the exact layer; taking it to be the radius gives
the equations in the exterior convention.
-/

noncomputable section

open Set Real

namespace HawkingRadiation.Layer

open Support

variable {l c δ : ℝ}

def pressureQ (r B q : ℝ → ℝ) (u : ℝ) : ℝ := q u * (B u)^2 / (r u)^2

def metricF (r B q : ℝ → ℝ) (u : ℝ) : ℝ := 1 - B u / r u + pressureQ r B q u

def density (F Q U : ℝ) : ℝ := F * U + Q/2

/-- Field equations in a parameter u, with dr/du = v and S = E. -/
structure Equations (r A F Q : ℝ → ℝ) (u v U : ℝ) : Prop where
  radial : |-(Q u)/2| ≤ density (F u) (Q u) U
  tangential : |density (F u) (Q u) U| ≤ density (F u) (Q u) U
  control : (density (F u) (Q u) U + -(Q u)/2) / F u = U
  df : HasDerivAt F (v * (1 - F u - 2*density (F u) (Q u) U) / r u) u
  dA : HasDerivAt A (v * (A u * U) / r u) u
  dP : HasDerivAt (fun w => -(Q w)/2)
    (v * (2*density (F u) (Q u) U - U*(1-F u + 2*(-(Q u)/2))/2) / r u) u
  dW : HasDerivAt (fun w => (r w)^2 * Q w) (v * r u * (1-5*F u-Q u)*U) u

theorem equations_of_flow {r A B q : ℝ → ℝ} {u v U : ℝ}
    (hr : 0 < r u) (hB : 0 < B u) (hq : 0 ≤ q u) (hU : 0 ≤ U)
    (hf : 0 < metricF r B q u)
    (dr : HasDerivAt r v u)
    (dA : HasDerivAt A (v * (A u * U) / r u) u)
    (dB : HasDerivAt B (-v * B u * N (r u/B u) (q u) * U / r u) u)
    (dq : HasDerivAt q (-v * D (r u/B u) (q u) * U / r u) u) :
    Equations r A (metricF r B q) (pressureQ r B q) u v U := by
  let F := metricF r B q
  let Q := pressureQ r B q
  have hQ : 0 ≤ Q u := div_nonneg (mul_nonneg hq (sq_nonneg _)) (sq_nonneg _)
  have he : Q u / 2 ≤ density (F u) (Q u) U := le_add_of_nonneg_left (mul_nonneg hf.le hU)
  have dQ : HasDerivAt Q (v*((1-5*F u-Q u)*U-2*Q u)/r u) u := by
    convert (dq.mul (dB.fun_pow 2)).div (dr.fun_pow 2) (by positivity) using 1
    · rfl
    simp only [F, Q, metricF, pressureQ, N, D, Pi.mul_apply]
    field_simp
    ring
  change Equations r A F Q u v U
  refine ⟨?_, ?_, ?_, ?_, dA, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · apply (div_eq_iff hf.ne').mpr
    unfold density
    ring
  · convert ((dB.div dr hr.ne').const_sub 1).add dQ using 1
    · rfl
    simp only [F, Q, metricF, pressureQ, density, N]
    field_simp
    ring
  · convert dQ.neg.div_const 2 using 1
    unfold density
    ring
  · convert (dr.fun_pow 2).mul dQ using 1
    field_simp
    ring

def U (l c : ℝ) : ℝ := -1 / (D (X l c) c * rate l c)

theorem U_pos (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : 0 < U l c := by
  unfold U
  exact div_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (D_X_pos hl hc) (rate_neg hl hc))

theorem exact_equations (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hδ : δ < 2)
    (hc : c ∈ Ioo (0 : ℝ) (1/4)) :
    Equations (radius l δ) (lapse l) (f l) (Q l) c (radius l δ c * rate l c) (U l c) := by
  have hc' := Ioo_subset_Icc_self hc
  have hr := radius_pos hl hδ hc'
  have hb := L_pos l c hδ
  have hd := D_X_pos hl hc'
  have ht := (rate_neg hl hc').ne
  have hq : pressureQ (radius l δ) (L l δ) id = Q l := by
    funext w
    have := L_pos l w hδ
    simp only [pressureQ, id_eq, radius, Q, mul_pow, mul_div_mul_right _ _ (by positivity :
      (L l δ w)^2 ≠ 0)]
  have hf : metricF (radius l δ) (L l δ) id = f l := by
    funext w
    have := L_pos l w hδ
    rw [metricF, hq, radius, f, div_mul_eq_div_div_swap, div_self this.ne']
  have hx : radius l δ c / L l δ c = X l c := mul_div_cancel_right₀ _ hb.ne'
  rw [← hq, ← hf]
  apply equations_of_flow hr hb hc.1.le (U_pos hl hc').le
  · rw [hf]
    linarith [f_gt_half hl hc']
  · exact (dradius hl δ hc').hasDerivAt (Icc_mem_nhds hc.1 hc.2)
  · convert dlapse hl hc' using 1
    unfold U
    field_simp
  · rw [hx, id_eq]
    convert dL hl δ hc' using 1
    unfold U
    field_simp
  · rw [hx, id_eq]
    convert hasDerivAt_id c using 1
    unfold U
    field_simp

/-- The derivative with respect to c is positive, hence the radial derivative is negative. -/
theorem dW_dc_pos (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hδ : δ < 2)
    (hc : c ∈ Ioo (0 : ℝ) (1/4)) :
    0 < deriv (fun v => (radius l δ v)^2 * Q l v) c := by
  rw [(exact_equations hl hδ hc).dW.deriv]
  have hc' := Ioo_subset_Icc_self hc
  have hr := radius_pos hl hδ hc'
  have hn : 1-5*f l c-Q l c < 0 := by
    linarith [f_gt_half hl hc', Q_nonneg l hc.1.le]
  exact mul_pos (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr (rate_neg hl hc')) hr) hn) (U_pos hl hc')

/-- Constant auxiliary mass, charge and lapse give both adjoining solutions. -/
theorem constant_equations {B q a r : ℝ} (hr : 0 < r) (hb : 0 < B) (hq : 0 ≤ q)
    (hf : 0 < 1 - B/r + q*B^2/r^2) :
    Equations id (fun _ => a) (fun u => 1 - B/u + q*B^2/u^2)
      (fun u => q*B^2/u^2) r 1 0 := by
  apply equations_of_flow (r := id) (B := fun _ => B) (q := fun _ => q)
    (A := fun _ => a) hr hb hq le_rfl hf (hasDerivAt_id r)
  all_goals simp only [mul_zero, zero_div]; exact hasDerivAt_const _ _

end HawkingRadiation.Layer
