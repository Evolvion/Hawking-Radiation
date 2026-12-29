import HawkingRadiation.AngularBarrier

/-! A weighted Euler functional gives the final inverse-frequency
factor in the growing solution. Only Λ ≥ 2 is needed in this step. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

private lemma exterior_weight {y p : ℝ → ℝ} {w r Y P : ℝ}
    (hr : 0 < r) (hy : 0 < y r) (hp : 0 < p r) (hw : 2*w^2*r^2 ≤ 1)
    (dy : HasDerivAt y Y r) (dp : HasDerivAt p P r)
    (hY : p r ≤ Y) (hP : (2/r^2-2*w^2)*y r ≤ P) :
    ∃ d, HasDerivAt (fun s => (1+2*w^2*s^2)*(y s/s^2+p s/s)) d r ∧ 0 ≤ d := by
  let z (s : ℝ) := y s/s^2+p s/s
  let d := Y/r^2-2*y r/r^3+P/r-p r/r^2
  have hd : HasDerivAt z d r := by
    refine ((dy.fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_pos hr _).ne').fun_add
      (dp.fun_div (hasDerivAt_id' r) hr.ne')).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  have hh : HasDerivAt (fun s => 1+2*w^2*s^2) (4*w^2*r) r := by
    refine ((((hasDerivAt_id' r).fun_pow 2).const_mul (2*w^2)).const_add 1).congr_deriv ?_
    norm_num
    ring
  have h₁ : 0 ≤ z r := by unfold z; positivity
  have h₂ : -(2*w^2*r*z r) ≤ d := by
    have hu := add_le_add (div_le_div_of_nonneg_right hY (sq_nonneg r))
      (div_le_div_of_nonneg_right hP hr.le)
    have hv := mul_nonneg (sq_nonneg w) hp.le
    unfold z d
    simp only [div_eq_mul_inv] at hu ⊢
    field_simp at hu ⊢
    linarith only [hu,mul_nonneg hv (pow_pos hr 3).le]
  refine ⟨_,hh.fun_mul hd,?_⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+2*w^2*r^2)
  have h₄ := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ w^2*r*z r)
  linarith only [h₃,h₄]

variable {e : Exterior} {α δ μ r Λ w L R : ℝ} {X : Mode e Λ w}

theorem Column.frequency (c : Column X L R) (h : Matched e α δ μ)
    (hΛ : 2 ≤ Λ) (hw : 0 < w) :
    X.p 12 ≤ 288*w*X.p R := by
  have h₀ : (12:ℝ) ∈ Icc 6 R := ⟨by norm_num,c.far⟩
  have hR := right_mem_Icc.mpr (h₀.1.trans h₀.2)
  have hp := (c.outside h hR).2
  let q := 1/(4*w)
  have hq : 0 < q := by unfold q; positivity
  rcases le_total q 12 with hq'|hq'
  · refine ((c.outer_mono h).2 h₀ hR c.far).trans ?_
    exact le_mul_of_one_le_left hp.le (by
      unfold q at hq'
      rw [div_le_iff₀ (by positivity)] at hq'
      linarith)
  have ht : q ≤ R := h.far_turn c.toTurning hw hΛ
  have hq₀ : q ∈ Icc 6 R := ⟨by linarith,ht⟩
  have hs : 2*w^2*q^2 ≤ 1 := by unfold q; field_simp; norm_num
  have hm : MonotoneOn (fun s =>
      (1+2*w^2*s^2)*(X.y s/s^2+X.p s/s)) (Icc 12 q) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro s h'
    have h₁ : 1 < s := by linarith [h'.1]
    have h₂ : s ∈ Icc 6 R := ⟨by linarith [h'.1],h'.2.trans ht⟩
    have h₃ := c.outside h h₂
    have hg := (e.speed_bounds h₁).1
    have hu := zero_lt_one.trans h₁
    refine exterior_weight hu h₃.1 h₃.2 ?_ (X.dy h₁) (X.dp h₁) ?_ ?_
    · exact le_trans (by gcongr; exact h'.2) hs
    · exact le_div_self h₃.2.le hg ((e.speed_bounds h₁).2.1.trans (e.f_lt_one h₁.le).le)
    · exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub (div_le_div_of_nonneg_right hΛ (sq_nonneg s)) le_rfl) h₃.1.le) (c.momentum_lower h h₂)
  have hi := c.outside h h₀
  have hj := c.outside h hq₀
  have hh : X.p 12/12 ≤ 2*(3*X.p q/q) := by
    refine le_trans ?_ ((hm (left_mem_Icc.mpr hq') (right_mem_Icc.mpr hq') hq').trans ?_)
    · exact (le_add_of_nonneg_left (div_nonneg hi.1.le (sq_nonneg 12))).trans
        (le_mul_of_one_le_left (by have := hi.1; have := hi.2; positivity) (by nlinarith))
    · have he := c.y_le h hq₀
      apply mul_le_mul (by linarith) _ (by have := hj.1; have := hj.2; positivity)
        (by norm_num)
      field_simp
      linarith
  have hu := (c.outer_mono h).2 hq₀ hR ht
  unfold q at hh
  field_simp at hh
  linarith [mul_le_mul_of_nonneg_left hu hw.le]

end HawkingRadiation.Angular
