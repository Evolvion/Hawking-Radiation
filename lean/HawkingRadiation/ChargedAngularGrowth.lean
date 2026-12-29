import HawkingRadiation.ChargedAngularEuler

/-!
# Growth of the Reissner–Nordström angular column

The charged Euler estimate runs twice, up to radius 2 and from radius
4 out to the frequency scale. Propagation across [2,4] supplies the
angular eigenvalue in the bound, uniformly in angular order.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open Angular Euler

namespace Model

variable {e : Exterior} {τ Λ w L R : ℝ} {X : Mode e Λ w}
variable (h : Model e τ) (c : Column X L R)

include h c

theorem inner_step : value X.u X.q τ 2 ≤ 11 * X.u 3 := by
  have h₂ : (2:ℝ) ∈ Icc L 6 := ⟨by linarith [c.cap], by norm_num⟩
  have h₃ : (3:ℝ) ∈ Icc L 6 := ⟨by linarith [c.cap], by norm_num⟩
  have hi := c.inside h₂
  have hm : MonotoneOn (fun r => X.u r - r*(X.q 2/9)) (Icc 2 3) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hh : 1 < r := by linarith [hr.1]
    have hg := (e.speed_bounds hh).1
    have hu := (e.speed_bounds hh).2.1.trans (e.f_lt_one hh.le).le
    have hd : r^2*e.g r ≤ 9 := (mul_le_of_le_one_right (sq_nonneg r) hu).trans
      (by linarith [pow_le_pow_left₀ (zero_lt_one.trans hh).le hr.2 2])
    refine ⟨_,(X.du r hh).fun_sub ((hasDerivAt_id' r).mul_const (X.q 2/9)),?_⟩
    rw [one_mul,sub_nonneg]
    exact (div_le_div_of_nonneg_left hi.2 (by positivity) hd).trans
      (div_le_div_of_nonneg_right (c.inner_mono.2 h₂
        ⟨h₂.1.trans hr.1,hr.2.trans h₃.2⟩ hr.1) (by positivity))
  have he := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have ht : 1 ≤ 2 - 1 + τ := by linarith [h.range.1]
  have hu := div_le_self (show 0 ≤ 2*X.u 2 by linarith [hi.1]) ht
  have hq := div_le_self hi.2 (one_le_pow₀ (n := 2) ht)
  unfold value
  linarith only [hu,hq,he,hi.1,c.inner_mono.1 h₂ h₃ (by norm_num)]


theorem core (hw : 0 < w) (hΛ : 2 ≤ Λ) : 1 ≤ 176*(w+τ)*X.u 3 := by
  have hτ := h.range.1
  have h₃ := c.inside (r := 3) ⟨by linarith [c.cap],by norm_num⟩
  rcases le_total 1 (8*(w+τ)) with hd|hd
  · exact one_le_mul_of_one_le_of_one_le (by linarith) h₃.1
  have hl : L-1 ≤ 2*w := by
    have hp := zero_lt_one.trans c.left
    have he := c.at_left
    rw [h.centrifugal_eq hp,div_mul_eq_mul_div,div_eq_iff (pow_pos hp _).ne'] at he
    have hu : L^4 ≤ 4 := by linarith [pow_le_pow_left₀ hp.le c.cap 4]
    have hs : (L-1)^2 ≤ (L-1+τ)*(L-1)*Λ := by
      have hh := sub_pos.mpr c.left
      refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (by linarith) hh.le) (by linarith))
      rw [sq]
      gcongr; linarith
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hs,he,mul_le_mul_of_nonneg_left hu (sq_nonneg w)]
  let d := 1 + 8*(w+τ) - τ
  have hd' : d ≤ 2 := by unfold d; linarith
  have hi := c.inside (r := d) ⟨by unfold d; linarith, by linarith⟩
  have hx : d-1+τ = 8*(w+τ) := by unfold d; ring
  have hh := propagate (X := X) h hw hΛ hd' hx.ge
    (by linarith only [hd,mul_le_mul_of_nonneg_right (show w ≤ 1 by linarith) hτ.le])
    (zero_lt_one.trans_le hi.1) hi.2
  have hv : 2/(8*(w+τ)) ≤ value X.u X.q τ d := by
    rw [value,hx]
    exact (div_le_div_of_nonneg_right (by linarith [hi.1]) (by positivity)).trans
      (le_add_of_nonneg_right (div_nonneg hi.2 (sq_nonneg _)))
  have ht := hv.trans (hh.1.trans (mul_le_mul_of_nonneg_left (h.inner_step c) (by norm_num)))
  rw [div_le_iff₀ (by positivity)] at ht
  linarith only [ht]

theorem boost (hΛ : 2 ≤ Λ) (hs : w^2 ≤ Λ/10000) : Λ*X.u 3 ≤ 2*X.q 4 := by
  have h₃ : (3:ℝ) ∈ Icc L 6 := ⟨by linarith [c.cap], by norm_num⟩
  have hu := c.inside h₃
  have hp : 0 ≤ Λ := by linarith
  have hm : MonotoneOn (fun r => X.q r - r*(Λ/2*X.u 3)) (Icc 3 4) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hh : 1 < r := by linarith [hr.1]
    have hg := (e.speed_bounds hh).1
    have he := mul_le_mul_of_nonneg_right (h.middle (r := r)
      ⟨by linarith [hr.1],by linarith [hr.2]⟩) hp
    rw [centrifugal,h.lapse,one_mul,div_mul_eq_mul_div (e.g r),
      le_div_iff₀ (pow_pos (zero_lt_one.trans hh) 2)] at he
    have ht : Λ/2 ≤ e.A r*Λ-w^2*r^2/e.g r := by
      rw [h.lapse,one_mul,le_sub_comm,div_le_iff₀ hg]
      linarith only [he,mul_le_mul_of_nonneg_right hs (sq_nonneg r),
        mul_nonneg hp (sq_nonneg r)]
    refine ⟨_,(X.dq r hh).fun_sub ((hasDerivAt_id' r).mul_const (Λ/2*X.u 3)),?_⟩
    rw [one_mul,sub_nonneg]
    exact mul_le_mul ht (c.inner_mono.1 h₃ ⟨h₃.1.trans hr.1,by linarith [hr.2]⟩ hr.1)
      (zero_le_one.trans hu.1) (by linarith)
  have he := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  linarith only [he,hu.2]

theorem outgoing : MonotoneOn X.p (Icc 6 R) ∧ X.q 4 ≤ 6*X.p 6 := by
  have h₆ : (6:ℝ) ∈ Icc L 6 := ⟨by linarith [c.cap],le_rfl⟩
  have hh := c.inside h₆
  have he := mul_le_mul_of_nonneg_right (h.half_speed le_rfl) (zero_le_one.trans hh.1)
  have hy : 0 < X.y 6 := by unfold Mode.y; linarith [hh.1]
  have hp : 0 ≤ X.p 6 := by unfold Mode.p; linarith [hh.1,hh.2]
  constructor
  · refine (cooperative (by linarith [c.far] : (6:ℝ) ≤ R) hy hp ?_).2
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hg := (e.speed_bounds hr').1
    exact ⟨1/e.g r,(potential e Λ r-w^2)/e.g r,by positivity,
      div_nonneg (sub_nonneg.mpr (c.outer _ hr)) hg.le,
      (X.dy hr').congr_deriv (by ring),X.dp hr'⟩
  · have hu := c.inner_mono.2 (show (4:ℝ) ∈ Icc L 6 from ⟨by linarith [c.cap],by norm_num⟩) h₆ (by norm_num)
    unfold Mode.p
    linarith only [hu,he,hh.1]

theorem outer (hw : 0 < w) (hΛ : 2 ≤ Λ) : X.q 4 ≤ 2048*w*X.p R := by
  have h₄ : (4:ℝ) ∈ Icc L 6 := ⟨by linarith [c.cap],by norm_num⟩
  have hi := c.inside h₄
  have h₆ : 6 ≤ R := by linarith [c.far]
  have ho := h.outgoing c
  have hR := right_mem_Icc.mpr h₆
  rcases le_total (1/128) w with hh|hh
  · have hu := ho.1 (left_mem_Icc.mpr h₆) hR h₆
    have hp : 0 ≤ X.p R := by linarith [hi.2,ho.2]
    linarith only [ho.2,hu,hp,mul_le_mul_of_nonneg_right hh hp]
  let d := 1/(8*w)
  let s := 1+d-τ
  have hd : 16 ≤ d := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hd' : 0 < d := by linarith
  have ht := h.range
  have hs : 6 ≤ s := by unfold s; linarith [ht.2]
  have hs' : s ≤ R := by
    have hu := (h.tail_bounds h₆ (by linarith : 0 ≤ Λ)).1
    have hp : 0 < R := by linarith
    rw [c.at_right,div_le_iff₀ (by positivity)] at hu
    have hf : 2*d ≤ R := by
      unfold d
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hu,hΛ]
    unfold s
    linarith [ht.1]
  have hx : s-1+τ = d := by unfold s; ring
  have he := propagate (X := X) h hw hΛ (show 4 ≤ s by linarith)
    (by linarith [ht.2]) (by rw [hx]; unfold d; field_simp; exact le_rfl)
    (zero_lt_one.trans_le hi.1) hi.2
  have hv : X.q 4/16 ≤ value X.u X.q τ 4 := by
    have hh₀ : 0 < 4-1+τ := by linarith [ht.1]
    have hh₁ : (4-1+τ)^2 ≤ 16 := by
      linarith only [pow_le_pow_left₀ hh₀.le (show 4-1+τ ≤ 4 by linarith [ht.2]) 2]
    exact (div_le_div_of_nonneg_left hi.2 (sq_pos_of_pos hh₀) hh₁).trans
      (le_add_of_nonneg_left (div_nonneg (by linarith [hi.1]) hh₀.le))
  have hr : d*value X.u X.q τ s ≤ 4*X.p s := by
    have hs₀ : 0 < s := by linarith
    have hu := mul_le_mul_of_nonneg_right (h.half_speed hs) he.2.1.le
    have hq : X.q s/d ≤ 4*(X.q s/s) := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left (show s ≤ 4*d by unfold s; linarith [ht.1]) he.2.2]
    rw [value,hx,mul_add,mul_div_cancel₀ _ hd'.ne',
      show d*(X.q s/d^2) = X.q s/d by field_simp,Mode.p]
    linarith only [hu,hq]
  have ha := ho.1 ⟨hs,hs'⟩ hR hs'
  unfold d at hr
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hr
  linarith only [hv,he.1,hr,mul_le_mul_of_nonneg_left ha hw.le]

theorem growth (hw : 0 < w) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ Λ/10000) :
    Λ ≤ (176*2*2048)*(w*(w+τ))*X.p R := by
  have ht := h.range.1
  have hu := mul_le_mul_of_nonneg_right (h.core c hw hΛ) (show 0 ≤ Λ by linarith)
  have hv := mul_le_mul_of_nonneg_left (h.boost c hΛ hs) (show 0 ≤ w+τ by positivity)
  have hz := mul_le_mul_of_nonneg_left (h.outer c hw hΛ) (show 0 ≤ w+τ by positivity)
  linarith only [hu,hv,hz]

end Model

end HawkingRadiation.Charged
