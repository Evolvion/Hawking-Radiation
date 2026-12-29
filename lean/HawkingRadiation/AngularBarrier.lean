import HawkingRadiation.AngularCuts

/-! # Growth in the forbidden region

A single fixed outer interval yields a factor proportional to the
angular eigenvalue. Its square already suffices for summability. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

lemma cooperative {a b : ℝ} {u p : ℝ → ℝ} (hab : a ≤ b)
    (hu : 0 < u a) (hp : 0 ≤ p a)
    (hd : ∀ r ∈ Icc a b, ∃ A B, 0 ≤ A ∧ 0 ≤ B ∧
      HasDerivAt u (A*p r) r ∧ HasDerivAt p (B*u r) r) :
    MonotoneOn u (Icc a b) ∧ MonotoneOn p (Icc a b) := by
  have ha := left_mem_Icc.mpr hab
  have hm : MonotoneOn (u*p) (Icc a b) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    obtain ⟨A,B,hA,hB,du,dp⟩ := hd r hr
    refine ⟨_,du.mul dp,?_⟩
    linarith only [mul_nonneg hA (sq_nonneg (p r)),mul_nonneg hB (sq_nonneg (u r))]
  have hh (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ u r*p r :=
    (mul_nonneg hu.le hp).trans (hm ha hr hr.1)
  have hn : MonotoneOn (fun r => u r^2) (Icc a b) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    obtain ⟨A,B,hA,_,du,_⟩ := hd r hr
    refine ⟨_,du.fun_pow 2,?_⟩
    norm_num
    linarith only [mul_nonneg hA (hh r hr)]
  have he (r : ℝ) (hr : r ∈ Icc a b) : 0 < u r := by
    by_contra! hle
    have hc : ContinuousOn u (Icc a b) := by
      intro t ht
      obtain ⟨_,_,_,_,du,_⟩ := hd t ht
      exact du.continuousAt.continuousWithinAt
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' hr.1 (hc.mono (Icc_subset_Icc_right hr.2))
      (show 0 ∈ Icc (u r) (u a) from ⟨hle,hu.le⟩)
    have h := (pow_pos hu 2).trans_le (hn ha ⟨hs.1,hs.2.trans hr.2⟩ hs.1)
    simp [hs'] at h
  constructor
  · apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    obtain ⟨_,_,hA,_,du,_⟩ := hd r hr
    exact ⟨_,du,mul_nonneg hA (nonneg_of_mul_nonneg_right (hh r hr) (he r hr))⟩
  · apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    obtain ⟨_,_,_,hB,_,dp⟩ := hd r hr
    exact ⟨_,dp,mul_nonneg hB (he r hr).le⟩

variable {e : Exterior} {α δ μ r Λ w L R : ℝ} {X : Mode e Λ w}

/-- The real transfer column with unit initial field and zero momentum. -/
structure Column (X : Mode e Λ w) (L R : ℝ) : Prop extends Turning e Λ w L R where
  start : X.u L = 1
  rest : X.q L = 0

namespace Column

variable (c : Column X L R)
include c

theorem inner_mono : MonotoneOn X.u (Icc L 6) ∧ MonotoneOn X.q (Icc L 6) := by
  refine cooperative (by linarith [c.cap]) (by rw [c.start]; norm_num)
    (by rw [c.rest]) ?_
  intro r hr
  have hp := c.left.trans_le hr.1
  have hg := (e.speed_bounds hp).1
  refine ⟨1/(r^2*e.g r),e.A r*Λ-w^2*r^2/e.g r,by positivity,?_,
    (X.du r hp).congr_deriv (by ring),X.dq r hp⟩
  have he := c.inner r hr
  unfold centrifugal at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (zero_lt_one.trans hp) _)] at he
  rw [sub_nonneg,div_le_iff₀ hg]
  linarith

theorem inside (hr : r ∈ Icc L 6) : 1 ≤ X.u r ∧ 0 ≤ X.q r := by
  have ha := left_mem_Icc.mpr (hr.1.trans hr.2)
  exact ⟨c.start.ge.trans (c.inner_mono.1 ha hr hr.1),
    c.rest.ge.trans (c.inner_mono.2 ha hr hr.1)⟩

theorem initial (h : Matched e α δ μ) :
    0 < X.y 6 ∧ 1/2*X.u 6 + X.q 6/6 ≤ X.p 6 ∧ 1/2 ≤ X.p 6 := by
  have hh := c.inside (r := 6) ⟨by linarith [c.cap],le_rfl⟩
  have he := add_le_add_left (mul_le_mul_of_nonneg_right
    (h.speed_half le_rfl) (zero_le_one.trans hh.1)) (X.q 6/6)
  unfold Mode.y Mode.p
  exact ⟨by linarith [hh.1],by linarith, by linarith [hh.1,hh.2]⟩

theorem outer_mono (h : Matched e α δ μ) :
    MonotoneOn X.y (Icc 6 R) ∧ MonotoneOn X.p (Icc 6 R) := by
  refine cooperative (by linarith [c.far]) (c.initial h).1
    (by linarith [(c.initial h).2.2]) ?_
  intro r hr
  have hp : 1 < r := by linarith [hr.1]
  have hg := (e.speed_bounds hp).1
  exact ⟨1/e.g r,(potential e Λ r-w^2)/e.g r,by positivity,
    div_nonneg (sub_nonneg.mpr (c.outer _ hr)) hg.le,
    (X.dy hp).congr_deriv (by ring),X.dp hp⟩

theorem outside (h : Matched e α δ μ) (hr : r ∈ Icc 6 R) :
    0 < X.y r ∧ 0 < X.p r := by
  have ha := left_mem_Icc.mpr (hr.1.trans hr.2)
  exact ⟨(c.initial h).1.trans_le ((c.outer_mono h).1 ha hr hr.1),
    lt_of_lt_of_le (by linarith [(c.initial h).2.2] : 0 < X.p 6)
      ((c.outer_mono h).2 ha hr hr.1)⟩

theorem y_le (h : Matched e α δ μ) (hr : r ∈ Icc 6 R) :
    X.y r ≤ 2*r*X.p r := by
  have hm : MonotoneOn (fun s => 2*s*X.p s-X.y s) (Icc 6 R) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro s hs
    have hs' : 1 < s := by linarith [hs.1]
    have hg := (e.speed_bounds hs').1
    have hp := c.outside h hs
    have he : X.p s/e.g s ≤ 2*X.p s := (div_le_iff₀ hg).mpr
      (by linarith [mul_le_mul_of_nonneg_right (h.speed_half hs.1) hp.2.le])
    refine ⟨_,((((hasDerivAt_id' s).const_mul 2).fun_mul (X.dp hs')).fun_sub (X.dy hs')),?_⟩
    have ht := mul_nonneg (show 0 ≤ s by linarith) (mul_nonneg
      (div_nonneg (sub_nonneg.mpr (c.outer _ hs)) hg.le) hp.1.le)
    linarith
  have hi := c.inside (r := 6) ⟨by linarith [c.cap],le_rfl⟩
  have he := hm (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  change 2*6*X.p 6-6*X.u 6 ≤ _ at he
  linarith [hi.2,(c.initial h).2.1]

theorem momentum_lower (h : Matched e α δ μ) (hr : r ∈ Icc 6 R) :
    (Λ/r^2 - 2*w^2)*X.y r ≤ (potential e Λ r-w^2)/e.g r*X.y r := by
  have hp : 0 < r := by linarith [hr.1]
  have hg := (h.speed_half hr.1)
  have hg' := (e.speed_bounds (r := r) (by linarith [hr.1])).1
  apply mul_le_mul_of_nonneg_right _ (c.outside h hr).1.le
  rw [le_div_iff₀ hg',h.vacuum hr.1,← h.speed_eq hr.1]
  have ht := mul_le_mul_of_nonneg_right hg (sq_nonneg w)
  have hh := mul_nonneg hg'.le (div_nonneg h.mass.1 (pow_pos hp 3).le)
  linarith only [ht,hh]

theorem boost (h : Matched e α δ μ) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ α^2/10000*Λ) :
    Λ/32 * X.p 6 ≤ X.p 12 := by
  have hΛ₀ : 0 ≤ Λ := by linarith
  have h₆ : (6:ℝ) ∈ Icc 6 R := ⟨le_rfl,by linarith [c.far]⟩
  have h₉ : (9:ℝ) ∈ Icc 6 R := ⟨by norm_num,by linarith [c.far]⟩
  have hp := (c.outside h h₆).2
  have hu : 3*X.p 6 ≤ X.y 9 := by
    have hm : MonotoneOn (fun r => X.y r-r*X.p 6) (Icc 6 R) := by
      apply Transfer.mono_of_deriv (convex_Icc _ _)
      intro r hr
      have hh : 1 < r := by linarith [hr.1]
      have hg := (e.speed_bounds hh).1
      refine ⟨_,(X.dy hh).fun_sub ((hasDerivAt_id' r).mul_const (X.p 6)),?_⟩
      rw [one_mul,sub_nonneg,le_div_iff₀ hg]
      exact (mul_le_of_le_one_right hp.le
        ((e.speed_bounds hh).2.1.trans (e.f_lt_one hh.le).le)).trans
        ((c.outer_mono h).2 h₆ hr hr.1)
    linarith [hm h₆ h₉ (by norm_num),(c.initial h).1]
  have hw : w^2 ≤ Λ/10000 := by
    have hh := pow_le_pow_left₀ h.positive.le h.unit 2
    linarith [mul_le_mul_of_nonneg_right hh hΛ₀]
  let d := Λ/288*(3*X.p 6)
  have hm : MonotoneOn (fun r => X.p r-r*d) (Icc 9 12) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hr' : r ∈ Icc 6 R := ⟨by linarith [hr.1],hr.2.trans c.far⟩
    have hr₀ : 1 < r := by linarith [hr.1]
    refine ⟨_,(X.dp hr₀).fun_sub ((hasDerivAt_id' r).mul_const d),?_⟩
    rw [one_mul,sub_nonneg]
    refine le_trans ?_ (c.momentum_lower h hr')
    have hh : Λ/12^2 ≤ Λ/r^2 := div_le_div_of_nonneg_left hΛ₀
      (pow_pos (zero_lt_one.trans hr₀) 2) (pow_le_pow_left₀ (by linarith) hr.2 _)
    exact mul_le_mul (by linarith) (hu.trans ((c.outer_mono h).1 h₉ hr' hr.1))
      (by positivity) (by linarith)
  have he := hm (left_mem_Icc.mpr (by norm_num))
    (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  unfold d at he
  linarith [(c.outside h h₉).2]

end Column
end HawkingRadiation.Angular
