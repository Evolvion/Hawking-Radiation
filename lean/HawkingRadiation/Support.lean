import HawkingRadiation.SupportDefs
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sharp supporting polynomial

The stationary equation has a uniformly negative divided difference on
the search interval. This gives existence, uniqueness and joint continuity
of the root. A double-root factorization then extends the supporting
inequality to the entire half-line, even where the denominator changes sign.
-/

noncomputable section

open Set

namespace HawkingRadiation.Support

variable {l c x y : ℝ}

/-- The stationary equation, written both as a rational expression and
as a cross product. -/
theorem R_eq (l c : ℝ) (hx : x ≠ 0) :
    R l x c = Nx x c * D x c - (N x c - l) * Dx x c := by
  unfold R Nx D N Dx
  field_simp
  ring

theorem D_lower (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 23/10 ≤ x) :
    483/50 ≤ D x c := by
  have hx0 : 0 < x := by linarith
  have h₁ : 0 ≤ (x - 23/10) * (4*x + 21/5 - 4*c) :=
    mul_nonneg (sub_nonneg.mpr hx) (by linarith [hc.2])
  have h₂ : 0 ≤ c * (14/5 - 8*c/x) :=
    mul_nonneg hc.1 (sub_nonneg.mpr ((div_le_iff₀ hx0).mpr (by linarith [hc.2])))
  unfold D
  linarith only [h₁, h₂, show c * (8*c/x) = 8*c^2/x by ring]

theorem Dx_lower (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 23/10 ≤ x) :
    62/5 ≤ Dx x c := by
  unfold Dx
  linarith [hc.2, show 0 ≤ 8*c^2/x^2 by positivity]

theorem R_left (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    0 < R l (23/10) c := by
  have h : R l (23/10) c = R (59/100) (23/10) c + (l-59/100)*Dx (23/10) c := by
    unfold R Dx
    ring
  rw [h]
  refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hl.1) ?_)
  · unfold R
    ring_nf
    linarith only [hc.1, hc.2, mul_nonneg (sub_nonneg.mpr hc.2) hc.1]
  · linarith [Dx_lower hc (le_refl (23/10))]

theorem R_right (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    R l (29/10) c < 0 := by
  have h : R l (29/10) c = R (63/100) (29/10) c - (63/100-l)*Dx (29/10) c := by
    unfold R Dx
    ring
  rw [h]
  have hD : 0 ≤ Dx (29/10) c := by linarith [Dx_lower hc (show (23:ℝ)/10 ≤ 29/10 by norm_num)]
  have h0 := mul_nonneg (sub_nonneg.mpr hl.2) hD
  have h1 : R (63/100) (29/10) c < 0 := by
    unfold R
    ring_nf
    linarith only [hc.1, sq_nonneg c]
  exact lt_of_le_of_lt (sub_le_self _ h0) h1

/-- Minus the divided difference of the stationary expression.
The formula also holds on the diagonal. -/
def slope (l c x y : ℝ) : ℝ :=
  8*(x+y-3-l) + 8*c/(x*y)*(5 - (3-l)*c*(1/x+1/y))

theorem R_sub (l c : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    R l x c - R l y c = (y-x)*slope l c x y := by
  unfold R slope
  field_simp
  ring

theorem slope_lower (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 23/10 ≤ x) (hy : 23/10 ≤ y) :
    77/10 < slope l c x y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h₁ : (3-l)*c ≤ 1 := by
    nlinarith only [hl.1, hc.2, mul_nonneg (sub_nonneg.mpr hl.1) hc.1]
  have h₂ : 1/x+1/y ≤ 1 := by
    have hu : 1/x ≤ 1/2 := (div_le_iff₀ hx0).mpr (by linarith)
    have hv : 1/y ≤ 1/2 := (div_le_iff₀ hy0).mpr (by linarith)
    linarith
  have h₃ : (3-l)*c*(1/x+1/y) ≤ 1*1 :=
    mul_le_mul h₁ h₂ (by positivity) zero_le_one
  have h₄ : 0 ≤ 8*c/(x*y) := div_nonneg (mul_nonneg (by norm_num) hc.1) (by positivity)
  unfold slope
  linarith only [hx, hy, hl.2, mul_nonneg h₄ (show 0 ≤ 5-(3-l)*c*(1/x+1/y) by linarith)]

theorem R_antitone (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : StrictAntiOn (fun x => R l x c) (Ici (23/10)) := by
  intro x hx y hy hxy
  change 23/10 ≤ x at hx
  change 23/10 ≤ y at hy
  apply sub_pos.mp
  rw [R_sub l c (by linarith : x ≠ 0) (by linarith : y ≠ 0)]
  exact mul_pos (sub_pos.mpr hxy) (by linarith [slope_lower hl hc hx hy])

theorem root_existsUnique (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    ∃! x : ℝ, x ∈ Icc (23/10 : ℝ) (29/10) ∧ R l x c = 0 := by
  have hcont : ContinuousOn (fun x => R l x c) (Icc (23/10) (29/10)) := by
    unfold R
    intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    fun_prop (disch := positivity)
  obtain ⟨x, hx, hr⟩ := intermediate_value_Icc' (by norm_num) hcont
    (show (0 : ℝ) ∈ Icc (R l (29/10) c) (R l (23/10) c) from
      ⟨(R_right hl hc).le, (R_left hl hc).le⟩)
  exact ⟨x, ⟨hx, hr⟩, fun y hy =>
    (R_antitone hl hc).injOn hy.1.1 hx.1 (hy.2.trans hr.symm)⟩

open Classical in
/-- The selected root. Only its values on the parameter rectangle are used. -/
def X (l c : ℝ) : ℝ :=
  if h : ∃ x ∈ Icc (23/10 : ℝ) (29/10), R l x c = 0 then h.choose else 0

def kappa (l c : ℝ) : ℝ := (N (X l c) c - l) / D (X l c) c

private theorem X_spec (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    X l c ∈ Icc (23/10 : ℝ) (29/10) ∧ R l (X l c) c = 0 := by
  have h := (root_existsUnique hl hc).exists
  unfold X
  rw [dite_eq_left h]
  exact h.choose_spec

theorem R_X (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : R l (X l c) c = 0 :=
  (X_spec hl hc).2

theorem X_mem (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : X l c ∈ Ioo (23/10 : ℝ) (29/10) := by
  have h := (X_spec hl hc).1
  constructor
  · apply h.1.lt_of_ne
    intro e
    have ht := R_X hl hc
    rw [← e] at ht
    exact (R_left hl hc).ne' ht
  · apply h.2.lt_of_ne
    intro e
    have ht := R_X hl hc
    rw [e] at ht
    exact (R_right hl hc).ne ht

theorem X_unique (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 23/10 ≤ x) (hr : R l x c = 0) : x = X l c :=
  (R_antitone hl hc).injOn hx (X_mem hl hc).1.le (hr.trans (R_X hl hc).symm)

theorem D_X_pos (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : 0 < D (X l c) c := by
  linarith only [D_lower hc (X_mem hl hc).1.le]

theorem kappa_mul_D (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : kappa l c * D (X l c) c = N (X l c) c - l :=
  div_mul_cancel₀ _ (D_X_pos hl hc).ne'

theorem kappa_mul_Dx (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : kappa l c * Dx (X l c) c = Nx (X l c) c := by
  have hx : X l c ≠ 0 := by linarith [(X_mem hl hc).1]
  have hr := R_X hl hc
  rw [R_eq _ _ hx] at hr
  apply mul_right_cancel₀ (D_X_pos hl hc).ne'
  rw [mul_right_comm, kappa_mul_D hl hc]
  exact (sub_eq_zero.mp hr).symm

/-- This preliminary lower bound suffices to locate the third root. -/
private theorem kappa_preliminary (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : 1/10 < kappa l c := by
  have hx := X_mem hl hc
  have hd : 0 < Dx (X l c) c := by linarith [Dx_lower hc hx.1.le]
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [kappa_mul_Dx hl hc]
  generalize X l c = u at hx ⊢
  have hu : (21:ℝ)/4 ≤ u^2 := by nlinarith only [hx.1]
  have h : 4*c/u^2 + 1/10*(8*c^2/u^2) ≤ 4/5*c := by
    have hu0 : 0 < u := by linarith [hx.1]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hu hc.1, mul_le_mul_of_nonneg_right hc.2 hc.1]
  unfold Dx Nx
  linarith only [hx.2, hc.2, h]

theorem kappa_upper (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : kappa l c ≤ 5/31 := by
  have hk : 0 ≤ kappa l c := by linarith [kappa_preliminary hl hc]
  have h := mul_le_mul_of_nonneg_left (Dx_lower hc (X_mem hl hc).1.le) hk
  rw [kappa_mul_Dx hl hc] at h
  unfold Nx at h
  have h₀ : 0 ≤ 4*c / (X l c)^2 :=
    div_nonneg (mul_nonneg (by norm_num) hc.1) (sq_nonneg _)
  linarith only [h, h₀]

/-- The simple root of the cubic obtained by multiplying the defect by x. -/
def z (l c : ℝ) : ℝ := (2*c^2 + c/kappa l c) / (X l c)^2

theorem z_lt_half (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : z l c < 1/2 := by
  have hk := kappa_preliminary hl hc
  have hx := (X_mem hl hc).1
  have hx0 : 0 < X l c := by linarith
  have h : c/kappa l c ≤ 5/2 := by
    apply (div_le_iff₀ (by linarith : 0 < kappa l c)).mpr
    linarith [hc.2]
  apply (div_lt_iff₀ (sq_pos_of_pos hx0)).mpr
  nlinarith only [hx, h, hc.2, mul_le_mul_of_nonneg_right hc.2 hc.1]

/-- Exact expansion around the double root. The derivative and value
terms are left explicit in this algebraic identity. -/
private theorem taylor_identity (l c k : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hk : k ≠ 0) :
    x*(k*D x c - N x c + l) =
      4*k*(x-y)^2*(x - (2*c^2 + c/k)/y^2) +
      x*((k*D y c - N y c + l) + (x-y)*(k*Dx y c - Nx y c)) := by
  unfold D N Dx Nx
  field_simp
  ring

theorem factorization (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : x ≠ 0) :
    x * (kappa l c * D x c - N x c + l) =
      4*kappa l c * (x-X l c)^2 * (x-z l c) := by
  have hX : X l c ≠ 0 := by linarith [(X_mem hl hc).1]
  have hk : kappa l c ≠ 0 := by linarith [kappa_preliminary hl hc]
  rw [taylor_identity _ _ _ hx hX hk, kappa_mul_D hl hc, kappa_mul_Dx hl hc]
  unfold z
  ring

theorem supporting (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 1/2 ≤ x) :
    0 ≤ kappa l c * D x c - N x c + l := by
  have hx0 : 0 < x := by linarith
  have hk : 0 < kappa l c := by linarith [kappa_preliminary hl hc]
  have hz : 0 < x - z l c := sub_pos.mpr ((z_lt_half hl hc).trans_le hx)
  apply nonneg_of_mul_nonneg_right _ hx0
  rw [factorization hl hc hx0.ne']
  positivity

theorem supporting_eq_iff (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 1/2 ≤ x) :
    kappa l c * D x c - N x c + l = 0 ↔ x = X l c := by
  have hx0 : 0 < x := by linarith
  have hk : 0 < kappa l c := by linarith [kappa_preliminary hl hc]
  have hz : 0 < x - z l c := sub_pos.mpr ((z_lt_half hl hc).trans_le hx)
  constructor
  · intro h
    by_contra hne
    have hs : 0 < (x-X l c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hpos : 0 < x * (kappa l c * D x c - N x c + l) := by
      rw [factorization hl hc hx0.ne']
      positivity
    rw [h, mul_zero] at hpos
    exact (lt_irrefl _) hpos
  · rintro rfl
    rw [kappa_mul_D hl hc]
    ring

/-- The point 2.8 gives a uniformly better lower bound than the
initial one from the stationarity relation. -/
theorem kappa_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    11/100 < kappa l c ∧ kappa l c < 81/500 := by
  refine ⟨?_, by linarith only [kappa_upper hl hc]⟩
  have h : 11/100 * D (14/5) c < N (14/5) c - l := by
    unfold D N
    ring_nf
    linarith only [hl.2, hc.1, sq_nonneg c]
  have hd : 0 ≤ D (14/5) c := by
    linarith only [D_lower hc (show (23:ℝ)/10 ≤ 14/5 by norm_num)]
  apply lt_of_mul_lt_mul_right _ hd
  linarith only [h, supporting hl hc (show (1:ℝ)/2 ≤ 14/5 by norm_num)]

/-- A uniform quadratic version of the supporting inequality. -/
theorem supporting_gap (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 1/2 ≤ x) :
    (x - X l c)^2 / 25 ≤ kappa l c * D x c - N x c + l := by
  have hx0 : 0 < x := by linarith
  have hk := (kappa_bounds hl hc).1
  have hX0 : 0 < X l c := by linarith [(X_mem hl hc).1]
  have hz : z l c < 5/11 := by
    have h : c/kappa l c ≤ 25/11 := by
      apply (div_le_iff₀ (by linarith : 0 < kappa l c)).mpr
      linarith [hc.2]
    apply (div_lt_iff₀ (sq_pos_of_pos hX0)).mpr
    nlinarith only [(X_mem hl hc).1, h, hc.2, mul_le_mul_of_nonneg_right hc.2 hc.1]
  have h₁ : x/25 ≤ 4*kappa l c * (x-z l c) := by
    have h₂ : x/11 ≤ x-z l c := by linarith
    have h₃ := mul_le_mul hk.le h₂ (by positivity) (show 0 ≤ kappa l c by linarith)
    linarith only [h₃]
  apply le_of_mul_le_mul_left _ hx0
  rw [factorization hl hc hx0.ne']
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x-X l c))]

/-- A small residual certifies a small error in the root. -/
theorem residual_bound (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) (hx : 23/10 ≤ x) :
    77/10 * |X l c - x| ≤ |R l x c| := by
  have hX := (X_mem hl hc).1.le
  have hs := slope_lower hl hc hx hX
  have hr := R_sub l c (by linarith : x ≠ 0) (by linarith : X l c ≠ 0)
  rw [R_X hl hc, sub_zero] at hr
  rw [hr, abs_mul, abs_of_pos (by linarith : 0 < slope l c x (X l c)), mul_comm]
  exact mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)

/-- The closed parameter rectangle, in the order (supporting slope, charge). -/
def params : Set (ℝ × ℝ) := Icc (59/100 : ℝ) (63/100) ×ˢ Icc (0 : ℝ) (1/4)

theorem continuousOn_X : ContinuousOn (fun p : ℝ × ℝ => X p.1 p.2) params := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  have h : Continuous (fun q : ℝ × ℝ => R q.1 (X p.1 p.2) q.2) := by
    unfold R
    fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := p)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro q hq hqp
  have hsmall := hd hqp
  rw [Real.dist_eq, R_X hp.1 hp.2, sub_zero] at hsmall
  rw [Real.dist_eq]
  linarith only [residual_bound hq.1 hq.2 (X_mem hp.1 hp.2).1.le, hsmall, hε]

theorem continuousOn_N_X :
    ContinuousOn (fun p : ℝ × ℝ => N (X p.1 p.2) p.2) params := by
  have hX := continuousOn_X
  have h : ∀ p ∈ params, X p.1 p.2 ≠ 0 := fun p hp => by linarith [(X_mem hp.1 hp.2).1]
  unfold N
  fun_prop (disch := exact h)

theorem continuousOn_D_X :
    ContinuousOn (fun p : ℝ × ℝ => D (X p.1 p.2) p.2) params := by
  have hX := continuousOn_X
  have h : ∀ p ∈ params, X p.1 p.2 ≠ 0 := fun p hp => by linarith [(X_mem hp.1 hp.2).1]
  unfold D
  fun_prop (disch := exact h)

theorem continuousOn_kappa :
    ContinuousOn (fun p : ℝ × ℝ => kappa p.1 p.2) params :=
  (continuousOn_N_X.sub continuous_fst.continuousOn).div continuousOn_D_X
    (fun _ hp => (D_X_pos hp.1 hp.2).ne')

theorem continuousOn_inv_D_X :
    ContinuousOn (fun p : ℝ × ℝ => 1 / D (X p.1 p.2) p.2) params :=
  continuousOn_const.div continuousOn_D_X (fun _ hp => (D_X_pos hp.1 hp.2).ne')

end HawkingRadiation.Support
