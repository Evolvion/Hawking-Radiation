import HawkingRadiation.ChargedAngularGeometry

/-!
# One weighted Euler functional in the charged radial variable

Put x = r−1+τ. On the interval 8(w+τ) ≤ x ≤ 1/(8w), the radial
coefficient r²g = x(x−τ) lies between x²/2 and x². The same functional
then works on both sides of the fixed angular barrier.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open Angular

namespace Euler

def modifier (w x : ℝ) : ℝ := 1 + 8*w^2*x^2 - 8*w^2/x^2
def value (u q : ℝ → ℝ) (τ r : ℝ) : ℝ :=
  2*u r/(r-1+τ) + q r/(r-1+τ)^2
def score (u q : ℝ → ℝ) (τ w r : ℝ) : ℝ :=
  modifier w (r-1+τ) * value u q τ r

variable {e : Exterior} {τ x r Λ w L R : ℝ}

theorem bounds (hx : 0 < x) (hi : 8*w ≤ x) (ho : 8*w*x ≤ 1) (hw : 0 < w) :
    1/2 ≤ modifier w x ∧ modifier w x ≤ 2 ∧ 16*w^2*(x^2+1/x^2) ≤ 1 := by
  have ha := pow_le_pow_left₀ (by positivity) ho 2
  have hb : 8*w^2/x^2 ≤ 1/8 := (div_le_iff₀ (sq_pos_of_pos hx)).mpr (by
    linarith only [pow_le_pow_left₀ (by positivity) hi 2])
  unfold modifier
  simp only [div_eq_mul_inv] at hb ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hb,
    show 0 ≤ 8*w^2*(x^2)⁻¹ by positivity,show 0 ≤ 8*w^2*x^2 by positivity]

theorem dscore {u q : ℝ → ℝ} {a b : ℝ}
    (hx : 0 < x) (he : r-1+τ = x) (hf : modifier w x ∈ Icc (0:ℝ) 2)
    (hu : 0 ≤ u r) (hq : 0 ≤ q r) (du : HasDerivAt u a r) (dq : HasDerivAt q b r)
    (ha : q r/x^2 ≤ a) (hb : (2-16*w^2*(x^2+1/x^2))*u r ≤ b) :
    ∃ d, HasDerivAt (score u q τ w) d r ∧ 0 ≤ d := by
  let s (t : ℝ) := t-1+τ
  have hs : HasDerivAt s 1 r := ((hasDerivAt_id' r).sub_const 1).add_const τ
  have hp : 0 < s r := by unfold s; rwa [he]
  let D := 2*a/x-2*u r/x^2+b/x^2-2*q r/x^3
  have hd : HasDerivAt (value u q τ) D r := by
    refine ((((du.const_mul 2).fun_div hs hp.ne').fun_add
      (dq.fun_div (hs.fun_pow 2) (pow_pos hp _).ne'))).congr_deriv ?_
    unfold D
    rw [show s r = x from he]
    norm_num
    field_simp
    ring
  let C := 8*w^2*(x+1/x^3)
  have hc : HasDerivAt (fun t => modifier w (s t)) (2*C) r := by
    refine ((((hs.fun_pow 2).const_mul (8*w^2)).const_add 1).fun_sub
      ((hasDerivAt_const _ (8*w^2)).fun_div (hs.fun_pow 2) (pow_pos hp _).ne')).congr_deriv ?_
    unfold C
    rw [show s r = x from he]
    norm_num
    field_simp
    ring
  refine ⟨_,hc.fun_mul hd,?_⟩
  have hv : 0 ≤ value u q τ r := by unfold value; rw [he]; positivity
  have hv' : 0 ≤ C*value u q τ r := mul_nonneg (by unfold C; positivity) hv
  have hh : -(C*value u q τ r) ≤ D := by
    unfold D C value
    rw [he]
    field_simp at ha hb ⊢
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
      mul_le_mul_of_nonneg_right hb hx.le,
      mul_nonneg (mul_nonneg (sq_nonneg w) hq) (show 0 ≤ x^4+1 by positivity)]
  rw [show s r = x from he]
  linarith only [mul_le_mul_of_nonneg_left hh hf.1,mul_le_mul_of_nonneg_right hf.2 hv']

theorem loss_bound (h : Model e τ) (hr : 1 < r) (he : r-1+τ = x) (hd : 2*τ ≤ x) :
    w^2*r^2/e.g r ≤ 16*w^2*(x^2+1/x^2) := by
  have hp := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  have hx : 0 < x := by linarith [h.range.1]
  have hu : r^4 ≤ 8*(x^4+1) := by
    have hh := pow_le_pow_left₀ hp.le (show r ≤ x+1 by linarith [h.range.1]) 4
    linarith only [hh,mul_nonneg (sq_nonneg (x-1))
      (show 0 ≤ 7*x^2+10*x+7 by positivity)]
  have hh : x^2 ≤ 2*(r^2*e.g r) := by
    rw [h.metric_eq hp,he]
    linarith only [mul_le_mul_of_nonneg_left (show x ≤ 2*(r-1) by linarith) hx.le]
  have hs : r^4*x^2 ≤ 16*(x^4+1)*(r^2*e.g r) := by
    linarith only [mul_le_mul hu hh (sq_nonneg x) (by positivity)]
  rw [div_le_iff₀ hg]
  have hi : r^2*x^2 ≤ 16*(x^4+1)*e.g r := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [hs]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg w)]

variable {X : Mode e Λ w} {a b : ℝ}

/-- The factor four absorbs the endpoint values of the modifier. -/
theorem propagate (h : Model e τ) (hw : 0 < w) (hΛ : 2 ≤ Λ) (hab : a ≤ b)
    (hi : 8*(w+τ) ≤ a-1+τ) (ho : 8*w*(b-1+τ) ≤ 1)
    (ha : 0 < X.u a) (hq : 0 ≤ X.q a) :
    value X.u X.q τ a ≤ 4*value X.u X.q τ b ∧ 0 < X.u b ∧ 0 ≤ X.q b := by
  have hτ := h.range.1
  have ha₁ : 1 < a := by linarith
  have hf (r : ℝ) (hr : r ∈ Icc a b) :
      1/2 ≤ modifier w (r-1+τ) ∧ modifier w (r-1+τ) ≤ 2 ∧
        16*w^2*((r-1+τ)^2+1/(r-1+τ)^2) ≤ 1 :=
    bounds (by linarith [hr.1]) (by linarith [hr.1])
      (le_trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)) ho) hw
  have hu (r : ℝ) (hr : r ∈ Icc a b) : w^2*r^2/e.g r ≤ 16*w^2*((r-1+τ)^2+1/(r-1+τ)^2) :=
    loss_bound h (ha₁.trans_le hr.1) rfl (by linarith [hr.1])
  have hm : MonotoneOn X.u (Icc a b) ∧ MonotoneOn X.q (Icc a b) := by
    refine cooperative hab ha hq ?_
    intro r hr
    have hr' := ha₁.trans_le hr.1
    have hg := (e.speed_bounds hr').1
    refine ⟨1/(r^2*e.g r), e.A r*Λ-w^2*r^2/e.g r, by positivity, ?_,
      (X.du r hr').congr_deriv (by ring), X.dq r hr'⟩
    rw [h.lapse,one_mul]
    linarith only [hΛ,hu r hr,(hf r hr).2.2]
  have hp (r : ℝ) (hr : r ∈ Icc a b) : 0 < X.u r ∧ 0 ≤ X.q r :=
    ⟨ha.trans_le (hm.1 (left_mem_Icc.mpr hab) hr hr.1),
      hq.trans (hm.2 (left_mem_Icc.mpr hab) hr hr.1)⟩
  have hs : MonotoneOn (score X.u X.q τ w) (Icc a b) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hr' := ha₁.trans_le hr.1
    have hg := (e.speed_bounds hr').1
    have h₀ := hp r hr
    have h₁ := hf r hr
    refine dscore (by linarith : 0 < r-1+τ) rfl ⟨by linarith [h₁.1],h₁.2.1⟩
      h₀.1.le h₀.2 (X.du r hr') (X.dq r hr') ?_ ?_
    · apply div_le_div_of_nonneg_left h₀.2 (by positivity)
      rw [h.metric_eq (zero_lt_one.trans hr'),sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · rw [h.lapse,one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hΛ,hu r hr]) h₀.1.le
  have h₀ := left_mem_Icc.mpr hab
  have h₁ := right_mem_Icc.mpr hab
  have hb := hp b h₁
  refine ⟨?_,hb⟩
  have hv (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ value X.u X.q τ r := by
    have hx : 0 < r-1+τ := by linarith [hr.1]
    obtain ⟨h₁',h₂'⟩ := hp r hr
    unfold value
    positivity
  have hh := hs h₀ h₁ hab
  unfold score at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (hf a h₀).1 (hv a h₀),
    mul_le_mul_of_nonneg_right (hf b h₁).2.1 (hv b h₁)]

end Euler

end HawkingRadiation.Charged
