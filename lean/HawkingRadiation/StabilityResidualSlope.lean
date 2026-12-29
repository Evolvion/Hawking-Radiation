import HawkingRadiation.StabilityResidualClip

/-! # A pointwise price for tangential stress at a clipped charge -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Exterior

open Support

variable (e : Exterior) {l r w d : ℝ}

def T (r : ℝ) := e.A r * (e.W r-e.Z r)
def F (l r : ℝ) := e.score l r (e.Z r)
def residualPrimitive (l r : ℝ) := e.T r + 1000000 * e.F l r

private theorem feasible_Z (r : ℝ) : e.Z r ∈ Icc 0 (e.Z r) := ⟨e.Z_nonneg _,le_rfl⟩

theorem residual_marginal (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hr : 1 < r)
    (hr' : r ≤ 6) (hw : w ∈ Icc 0 (e.Z r)) :
    1 ≤ 1000000 * e.marginal l r w := by
  have hr₀ := zero_lt_one.trans hr
  have hL := e.L_pos hr.le hw.1
  have h₁ : 1 ≤ e.L r w := (e.mass_ge_one hr.le).trans (le_add_of_nonneg_right
    (div_nonneg hw.1 hr₀.le))
  have hx : e.x r w ≤ 6 := (div_le_iff₀ hL).mpr (by linarith)
  have hc := e.c_mem hr.le hw
  have hk := kappa_bounds hl hc
  have hk₀ : 0 ≤ kappa l (e.c r w) := by linarith [hk.1]
  have hb : r * e.L r w ≤ 6*12 := mul_le_mul hr'
    (by linarith [(e.L_bounds hr.le hw).2]) hL.le (by norm_num)
  rw [marginal,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (show e.x r w - 2*e.c r w ≤ 6 by
    linarith only [hx,hc.1]) hk₀
  linarith only [hu,hb,hk.2]

theorem residual_F_deriv (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hr : 1 < r)
    (hz : HasDerivWithinAt e.Z d (Ioi r) r) :
    HasDerivWithinAt (e.F l) (e.drift l r (e.Z r) + e.marginal l r (e.Z r) * d)
      (Ioi r) r := by
  have hr₀ := zero_lt_one.trans hr
  have hL := e.L_pos hr.le (e.Z_nonneg r)
  have hA := e.A_pos hr.le
  have hd : HasDerivWithinAt (fun s => e.L s (e.Z s))
      (2*e.E r + (d*r-e.Z r*1)/r^2) (Ioi r) r :=
    (e.dM hr).hasDerivWithinAt.fun_add
      (hz.fun_div (hasDerivAt_id' r).hasDerivWithinAt hr₀.ne')
  have dc := hz.fun_div (hd.fun_pow 2) (pow_ne_zero _ hL.ne')
  have dK := (hasDerivAt_K hl (e.c_mem hr.le (e.feasible_Z r))).comp_hasDerivWithinAt r dc
  refine (((hd.log hL.ne').fun_add
    (((e.dA hr).log hA.ne').const_mul l).hasDerivWithinAt).fun_sub dK).congr_deriv ?_
  unfold drift marginal c x U
  field_simp
  ring

theorem residual_T_deriv (hr : 1 < r) (hz : HasDerivWithinAt e.Z d (Ioi r) r) :
    HasDerivWithinAt e.T
      (2*r*e.A r*e.V r + (r^2*(1-5*e.f r)-e.Z r)*e.A r*(e.U r/r)-e.A r*d)
      (Ioi r) r := by
  have hr₀ := zero_lt_one.trans hr
  refine ((e.dA hr).hasDerivWithinAt.fun_mul
    ((e.dW hr).hasDerivWithinAt.fun_sub hz)).congr_deriv ?_
  unfold U W
  field_simp
  ring

private theorem absorbed (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hr : 1 < r) (hr' : r ≤ 6) :
    0 ≤ (r^2*(1-5*e.f r)-e.Z r)*e.A r*(e.U r/r) + 1000000*e.drift l r (e.Z r) := by
  have hr₀ := zero_lt_one.trans hr
  have hL := e.L_pos hr.le (e.Z_nonneg r)
  have hZ : e.Z r ≤ r^2 := (min_le_left _ _).trans
    (pow_le_pow_left₀ (e.u_bounds hr.le).1 (e.u_bounds hr.le).2.1 2)
  have hc := e.c_mem hr.le (e.feasible_Z r)
  have hc₀ := hc.1
  have hk : 0 < kappa l (e.c r (e.Z r)) := by linarith [(kappa_bounds hl hc).1]
  have hm := e.mass_gain hr (e.feasible_Z r)
  have h₁ : -180 ≤ r^2*(1-5*e.f r)-e.Z r := by
    have hu := mul_le_mul_of_nonneg_left (e.f_lt_one hr.le).le (sq_nonneg r)
    nlinarith only [hu,hZ,pow_le_pow_left₀ hr₀.le hr' 2]
  have h₂ : 0 ≤ (r^2*(1-5*e.f r)-e.Z r)*e.A r + 1000000*l := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (e.A_pos hr.le).le,e.lapse_le_one hr.le,hl.1]
  have h₃ := mul_nonneg h₂ (div_nonneg (e.U_nonneg hr) hr₀.le)
  have h₄ : 0 ≤ (1 + 2*kappa l (e.c r (e.Z r))*e.c r (e.Z r)) / e.L r (e.Z r) *
      (2*e.E r-e.Z r / r^2) := by positivity
  rw [drift,mul_div_assoc l]
  linarith only [h₃,h₄]

theorem residual_deriv (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hr : 1 < r)
    (hr' : r ≤ 6) (hA : 1/2 ≤ e.A r) :
    ∃ d, HasDerivWithinAt (e.residualPrimitive l) d (Ioi r) r ∧ e.V r ≤ d := by
  obtain ⟨d,hz,hcases⟩ := e.clipped_derivative hr
  have hf := e.residual_F_deriv hl hr hz
  have hv := e.V_nonneg hr.le
  have hm := e.residual_marginal hl hr hr' (e.feasible_Z r)
  have hr₀ := zero_lt_one.trans hr
  rcases hcases with hd | ⟨hw,hW⟩
  · have ht := e.residual_T_deriv hr hz
    refine ⟨_,ht.fun_add (hf.const_mul 1000000),?_⟩
    have hu := mul_le_mul_of_nonneg_right ((e.lapse_le_one hr.le).trans hm) hd
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul hr.le hA (by norm_num) hr₀.le) hv
    linarith only [hu,h₁,e.absorbed hl hr hr']
  have ht : HasDerivWithinAt e.T 0 (Ioi r) r := by
    refine ((e.dA hr).hasDerivWithinAt.fun_mul
      (hW.hasDerivWithinAt.fun_sub hz)).congr_deriv ?_
    rw [hw,sub_self,sub_self,mul_zero,mul_zero,add_zero]
  have hw' : e.W r ∈ Icc 0 (e.Z r) := hw ▸ e.feasible_Z r
  have he := (e.score_path hl hr hw' hW).unique (e.score_pressure hl hr hw')
  rw [hw,he] at hf
  rw [hw] at hm
  refine ⟨_,ht.fun_add (hf.const_mul 1000000),?_⟩
  have hu := e.U_nonneg hr
  have hs := supporting hl (e.c_mem hr.le hw') (e.x_lower hr.le hw')
  have hp := div_nonneg (mul_nonneg hs hu) hr₀.le
  have h₁ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*r*e.V r)
  linarith only [hp,h₁,mul_le_mul_of_nonneg_right hr.le hv,hv]

end HawkingRadiation.Exterior
