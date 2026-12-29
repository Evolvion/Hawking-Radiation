import HawkingRadiation.AngularOuter

/-! # Charged-core enhancement

For x = r−1+δ, the Euler functional 2φ/x + q/(A₀x²) grows after
multiplication by 1−2(w/A₀x)². This gives the extra inverse factor
of w+τ without an angular-order dependent comparison equation. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

def coreWeight (u p : ℝ → ℝ) (δ β r : ℝ) :=
  (1-2*β^2/(r-1+δ)^2)*(2*u r/(r-1+δ)+p r/(r-1+δ)^2)

private lemma interior_weight {u p : ℝ → ℝ} {β δ r Y P : ℝ}
    (hr : 0 < r-1+δ) (hy : 0 ≤ u r) (hp : 0 ≤ p r) (hw : 2*β^2 ≤ (r-1+δ)^2)
    (dy : HasDerivAt u Y r) (dp : HasDerivAt p P r)
    (hY : p r/(r-1+δ)^2 ≤ Y) (hP : (2-8*β^2/(r-1+δ)^2)*u r ≤ P) :
    ∃ d, HasDerivAt (coreWeight u p δ β) d r ∧ 0 ≤ d := by
  let x (s : ℝ) := s-1+δ
  let z (s : ℝ) := 2*u s/x s+p s/x s^2
  let d := 2*Y/x r-2*u r/x r^2+P/x r^2-2*p r/x r^3
  have hx : 0 < x r := hr
  have dx : HasDerivAt x 1 r := ((hasDerivAt_id' r).sub_const 1).add_const δ
  have hd : HasDerivAt z d r := by
    refine ((((dy.const_mul 2).fun_div dx hx.ne').fun_add
      (dp.fun_div (dx.fun_pow 2) (pow_pos hx _).ne'))).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  have hh : HasDerivAt (fun s => 1-2*β^2/x s^2) (4*β^2/x r^3) r := by
    refine (((hasDerivAt_const r (2*β^2)).fun_div (dx.fun_pow 2)
      (pow_pos hx _).ne').const_sub 1).congr_deriv ?_
    norm_num
    field_simp
    ring
  have h₁ : 0 ≤ z r := by unfold z; positivity
  have h₂ : -(4*β^2/x r^3*z r) ≤ d := by
    change p r/x r^2 ≤ Y at hY
    change (2-8*β^2/x r^2)*u r ≤ P at hP
    have hu := add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hY (by norm_num : (0:ℝ) ≤ 2)) hx.le)
      (div_le_div_of_nonneg_right hP (sq_nonneg (x r)))
    have hv := mul_nonneg (sq_nonneg β) hp
    unfold z d
    field_simp at hu ⊢
    linarith only [mul_le_mul_of_nonneg_right hu hx.le,hv]
  have h₃ : 0 ≤ 1-2*β^2/x r^2 := sub_nonneg.mpr
    ((div_le_one (pow_pos hx _)).mpr hw)
  refine ⟨_,hh.fun_mul hd,?_⟩
  have h₄ := mul_le_mul_of_nonneg_left h₂ h₃
  have h₅ : 0 ≤ 2*β^2/x r^2*(4*β^2/x r^3*z r) := by positivity
  linarith only [h₄,h₅]

variable {e : Exterior} {α δ μ r Λ w L R : ℝ} {X : Mode e Λ w}

namespace Column

variable (c : Column X L R) (h : Matched e α δ μ)
include c h

private theorem core_mono (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    MonotoneOn (coreWeight X.u (fun s => X.q s/e.A 1) δ (w/e.A 1))
      (Icc (1+foot e α w-δ) (1+1/4-δ)) := by
  apply Transfer.mono_of_deriv (convex_Icc _ _)
  intro r hr
  have hδ := h.charge.1
  have ha := e.A_pos (r := 1) le_rfl
  have hα := h.positive
  obtain ⟨hd,h₀,h₁⟩ := h.foot_bounds hw
  have hr₀ : 1 < r := by linarith [hr.1]
  have hr₁ : r ≤ 5/4 := by linarith [hr.2]
  have hp := zero_lt_one.trans hr₀
  have hg := (e.speed_bounds hr₀).1
  have hx : 0 < r-1+δ := by linarith
  have hf : foot e α w ≤ r-1+δ := by linarith [hr.1]
  have hs : 8*(w/e.A 1) ≤ r-1+δ := by
    rw [← mul_div_assoc,div_le_iff₀ ha]
    exact h₀.trans (mul_le_mul h.floor hf hd.le ha.le |>.trans_eq (mul_comm _ _))
  have hi := c.inside (r := r)
    ⟨by linarith [h.near_turn c.toTurning hw hΛ],by linarith⟩
  obtain ⟨hf',hA⟩ := h.core r ⟨hr₀.le,by linarith⟩
  have he : r^2*e.g r = e.A 1*((r-1+δ)*(r-1)) := by
    rw [Exterior.g,hA,hf',Layer.RN]
    field_simp
    ring
  refine interior_weight hx (zero_le_one.trans hi.1) (div_nonneg hi.2 ha.le) ?_
    (X.du r hr₀) ((X.dq r hr₀).div_const (e.A 1)) ?_ ?_
  · linarith [pow_le_pow_left₀ (by positivity) hs 2,sq_nonneg (w/e.A 1)]
  · rw [div_div]
    refine div_le_div_of_nonneg_left hi.2 (by positivity) ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; gcongr; linarith) ha.le
  · rw [hA,mul_div_right_comm _ (X.u r)]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hi.1)
    rw [sub_div,mul_div_cancel_left₀ _ ha.ne']
    have hv : w^2*r^2/e.g r/e.A 1 ≤ 8*(w/e.A 1)^2/(r-1+δ)^2 := by
      have ht : (r-1+δ)*r^4 ≤ 8*(r-1) := by
        have hj := pow_le_pow_left₀ hp.le hr₁ 4
        norm_num at hj
        linarith [mul_le_mul_of_nonneg_left hj hx.le]
      have ht' : (r-1+δ)^2*r^2*e.A 1 ≤ 8*e.g r := by
        have hg' := mul_le_mul_of_nonneg_right ht (mul_nonneg hx.le ha.le)
        apply le_of_mul_le_mul_left _ (pow_pos hp 2)
        linarith only [hg',he]
      field_simp
      linarith only [ht']
    linarith

theorem core_growth (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    α^2 ≤ 768*(w+e.τ)*X.p 6 := by
  let d := foot e α w
  have ha := e.A_pos (r := 1) le_rfl
  have hα := h.positive
  obtain ⟨hd,h₀,h₁⟩ := h.foot_bounds hw
  change 0 < d at hd
  suffices hh : 1/d ≤ 96*X.p 6/α by
    unfold d foot at hh
    have ht := e.temperature.1
    field_simp at hh
    linarith
  rcases le_total (1/4) d with hu|hu
  · have hh : 1/d ≤ 4 := (div_le_iff₀ hd).mpr (by linarith)
    exact hh.trans ((le_div_iff₀ hα).mpr (by linarith [h.unit,(c.initial h).2.2]))
  let r := 1+d-δ
  let s := 1+1/4-δ
  have hrs : r ≤ s := by unfold r s; linarith
  have hr : r ∈ Icc L 6 :=
    ⟨by unfold r d; linarith [h.near_turn c.toTurning hw hΛ],
      by unfold r; linarith [h.charge.1]⟩
  have hs : s ∈ Icc L 6 := ⟨hr.1.trans hrs,by unfold s; linarith [h.charge.1]⟩
  have hi := c.inside hr
  have hj := c.inside hs
  have hq : 8*(w/e.A 1) ≤ d := by
    rw [← mul_div_assoc,div_le_iff₀ ha]
    exact h₀.trans ((mul_le_mul_of_nonneg_right h.floor hd.le).trans_eq (mul_comm _ _))
  have hm : 1/d ≤ 8*X.u s+16*(X.q s/e.A 1) := by
    have hh := c.core_mono h hw hΛ (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs) hrs
    unfold coreWeight at hh
    rw [show r-1+δ = d by unfold r; ring,show s-1+δ = 1/4 by unfold s; ring] at hh
    refine le_trans ?_ (hh.trans ?_)
    · have hβ : 2*(w/e.A 1)^2/d^2 ≤ 1/2 :=
        (div_le_iff₀ (pow_pos hd 2)).mpr (by
          linarith [pow_le_pow_left₀ (by positivity) hq 2,sq_nonneg (w/e.A 1)])
      have he : 2/d ≤ 2*X.u r/d+X.q r/e.A 1/d^2 :=
        (div_le_div_of_nonneg_right (by linarith [hi.1]) hd.le).trans
          (le_add_of_nonneg_right (div_nonneg (div_nonneg hi.2 ha.le) (sq_nonneg _)))
      exact (show 1/d = 1/2*(2/d) by ring).le.trans
        (mul_le_mul (by linarith) he (by positivity) (by linarith))
    · have hp : 0 ≤ 2*X.u s/(1/4)+X.q s/e.A 1/(1/4)^2 :=
        by have := hj.2; have := zero_le_one.trans hj.1; positivity
      refine (mul_le_of_le_one_left hp (sub_le_self _ (by positivity))).trans_eq ?_
      ring
  refine hm.trans ((le_div_iff₀ hα).mpr ?_)
  have hf := c.inner_mono.1 hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2
  have hg := c.inner_mono.2 hs (right_mem_Icc.mpr (hs.1.trans hs.2)) hs.2
  have hA := mul_le_of_le_one_right (zero_le_one.trans hj.1) h.unit
  have hB := mul_le_mul_of_nonneg_left h.floor (div_nonneg hj.2 ha.le)
  rw [div_mul_cancel₀ _ ha.ne'] at hB
  linarith only [hf,hg,hA,hB,(c.initial h).2.1,hj.1]

theorem growth (hw : 0 < w) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ α^2/10000*Λ) :
    α^2*Λ ≤ (768*32*288)*(w*(w+e.τ))*X.p R := by
  have ht := e.temperature.1
  have he := mul_le_mul_of_nonneg_right (c.core_growth h hw hΛ) (by linarith : 0 ≤ Λ)
  have hh := mul_le_mul_of_nonneg_left (c.boost h hΛ hs) (by positivity : 0 ≤ w+e.τ)
  have hf := mul_le_mul_of_nonneg_left (c.frequency h hΛ hw) (by positivity : 0 ≤ w+e.τ)
  linarith only [he,hh,hf]

end Column
end HawkingRadiation.Angular
