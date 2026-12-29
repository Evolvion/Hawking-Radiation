import HawkingRadiation.LayerPaths
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # A smooth regularization in the charge parameter

Instead of convolving the pressure and solving another ODE, use a smooth
step in charge and open the radial coordinate by an amount δ². This gives
an explicit family by quadrature. Its radius remains strictly increasing
even where the charge profile is flat.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ContDiff

namespace HawkingRadiation.Layer

open Support

variable {ι : Type} [Paths ι] {l : ι} {c δ x u : ℝ}

theorem D_pos_aux (hx : 2 ≤ x) (hc : c ∈ Icc (0 : ℝ) (1/4)) : 0 < D x c := by
  have hx0 : 0 < x := by linarith
  have h₁ : 0 < (4*x-5-4*c)*x := mul_pos (by linarith [hc.2]) hx0
  have h₂ : 0 ≤ c*(12-8*c/x) :=
    mul_nonneg hc.1 (sub_nonneg.mpr ((div_le_iff₀ hx0).mpr (by linarith [hc.2])))
  unfold D
  linarith only [h₁, h₂, show c*(8*c/x) = 8*c^2/x by ring]

private theorem ratio_deriv_pos (hx : 2 ≤ x) (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    0 < (4*x-3)*D x c - (2*x^2-3*x+4*c)*Dx x c := by
  have hx0 : 0 < x := by linarith
  have hc0 := hc.1
  have h₁ : 0 ≤ 2-8*c := by linarith [hc.2]
  have h₂ : 0 < x-1-2*c := by linarith [hc.2]
  have h₃ : 0 < 48*x-32*c := by linarith [hc.2]
  have h₄ : 0 < 2-8*c ∨ 0 < c := by by_cases h : 0 < c; exact Or.inr h; exact Or.inl (by linarith)
  have he : (4*x-3)*D x c - (2*x^2-3*x+4*c)*Dx x c =
      (2-8*c)*x^2 + 16*c*(x-1-2*c) + c^2*(48*x-32*c)/x^2 := by
    unfold D Dx
    field_simp
    ring
  rw [he]
  rcases h₄ with h | h <;> positivity

theorem ratio_mono (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    MonotoneOn (fun x => x * N x c / D x c) (Ici (2:ℝ)) := by
  have hd : ∀ x ∈ Ici (2:ℝ), HasDerivAt (fun y => y * N y c / D y c)
      (((4*x-3)*D x c - (2*x^2-3*x+4*c)*Dx x c)/(D x c)^2) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have hi := hasDerivAt_id' x
    have hn : HasDerivAt (fun y => y*N y c) (4*x-3) x := by
      convert hi.mul (((hi.const_mul 2).sub_const 3).add
        ((hasDerivAt_const _ (4*c)).div hi hx0.ne')) using 1
      · rfl
      simp only [Pi.add_apply, Pi.div_apply]
      field_simp
      ring
    have hD : HasDerivAt (fun y => D y c) (Dx x c) x := by
      convert ((((hi.fun_pow 2).const_mul 4).sub (hi.const_mul (5+4*c))).add_const
        (12*c)).sub ((hasDerivAt_const _ (8*c^2)).div hi hx0.ne') using 1
      · rfl
      unfold Dx
      ring
    convert hn.div hD (D_pos_aux hx hc).ne' using 1
    unfold N
    field_simp
  apply monotoneOn_of_deriv_nonneg (convex_Ici 2) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact div_nonneg (ratio_deriv_pos (interior_subset hx) hc).le (sq_nonneg _)

/-- Parameter u increases outwards. For u ≤ 0 the core is exact, for
u ≥ 1 the metric is vacuum. Clamping δ only extends the parameter
dependence continuously beyond the physically used interval. -/
def q (δ u : ℝ) : ℝ := ci (charge δ) * (1-smoothTransition u)
def dq (δ u : ℝ) : ℝ := -ci (charge δ) * deriv smoothTransition u
def width (δ : ℝ) : ℝ := (charge δ)^2
def shape (l : ι) (δ u : ℝ) : ℝ := Paths.profile l (q δ u) + width δ * (u-1)

/-- This continuation avoids division by zero in the integrands in the
far core, where dq already vanishes. -/
def aux (l : ι) (δ u : ℝ) : ℝ :=
  Paths.profile l (q δ u) + width δ * (u*smoothTransition (u+1)-1)

theorem q_mem (δ u : ℝ) : q δ u ∈ Icc (0 : ℝ) (1/4) := by
  have hc := ci_mem (charge_mem δ)
  exact ⟨mul_nonneg hc.1.le (sub_nonneg.mpr (smoothTransition.le_one _)),
    (mul_le_of_le_one_right hc.1.le (sub_le_self _ (smoothTransition.nonneg _))).trans hc.2⟩

theorem width_bounds (δ : ℝ) : width δ ∈ Icc (0 : ℝ) (1/16) :=
  ⟨sq_nonneg _, by unfold width; nlinarith [(charge_mem δ).1, (charge_mem δ).2]⟩

theorem aux_gt (hl : l ∈ Paths.domain) (δ u : ℝ) : 2 < aux l δ u := by
  have hx := (Paths.range hl (q_mem δ u)).1
  have hw := width_bounds δ
  have h : -1 ≤ u*smoothTransition (u+1) := by
    rcases le_total u (-1) with hu|hu
    · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
      norm_num
    · linarith only [mul_le_mul_of_nonneg_right hu (smoothTransition.nonneg (u+1)),
        smoothTransition.le_one (u+1)]
  unfold aux
  linarith only [hx, hw.2, mul_le_mul_of_nonneg_left h hw.1]

theorem aux_eq_shape (l : ι) (δ : ℝ) (hu : 0 ≤ u) : aux l δ u = shape l δ u := by
  rw [aux, shape, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem dq_nonpos (δ u : ℝ) : dq δ u ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ci_mem (charge_mem δ)).1.le)
    smoothTransition.monotone.deriv_nonneg

theorem dq_zero (δ : ℝ) (hu : u ∉ Icc (0 : ℝ) 1) : dq δ u = 0 := by
  have h : smoothTransition =ᶠ[𝓝 u] (fun _ => smoothTransition u) := by
    rcases not_and_or.mp hu with h|h
    · have h' := lt_of_not_ge h
      filter_upwards [gt_mem_nhds h'] with t ht
      exact (smoothTransition.zero_of_nonpos (le_of_lt ht)).trans
        (smoothTransition.zero_of_nonpos h'.le).symm
    · have h' := lt_of_not_ge h
      filter_upwards [lt_mem_nhds h'] with t ht
      exact (smoothTransition.one_of_one_le (le_of_lt ht)).trans
        (smoothTransition.one_of_one_le h'.le).symm
  rw [dq, h.deriv_eq, deriv_const', mul_zero]

theorem q_hasDeriv (δ u : ℝ) : HasDerivAt (q δ) (dq δ u) u := by
  have hs : Differentiable ℝ smoothTransition :=
    smoothTransition.contDiff.differentiable (n := ∞) (by simp)
  convert ((hs u).hasDerivAt.const_sub 1).const_mul (ci (charge δ)) using 1
  · rfl
  unfold dq
  ring

theorem shape_hasDeriv (hl : l ∈ Paths.domain) (δ u : ℝ) :
    HasDerivAt (shape l δ) (Paths.tangent l (q δ u) * dq δ u + width δ) u := by
  have hx := (Paths.derivative hl (q_mem δ u)).comp_hasDerivAt u (q_hasDeriv δ u)
    (Eventually.of_forall (q_mem δ))
  convert hx.add (((hasDerivAt_id' u).sub_const 1).const_mul (width δ)) using 1
  · rfl
  rw [mul_one]

def W (l : ι) (δ u : ℝ) : ℝ := -dq δ u / D (aux l δ u) (q δ u)
def T (l : ι) (δ u : ℝ) : ℝ := -N (aux l δ u) (q δ u) * W l δ u
def A (l : ι) (δ u : ℝ) : ℝ := exp (∫ v in (1:ℝ)..u, W l δ v)
def B (l : ι) (δ u : ℝ) : ℝ := (2-δ) * exp (∫ v in (0:ℝ)..u, T l δ v)
def rad (l : ι) (δ u : ℝ) : ℝ := shape l δ u * B l δ u

theorem W_nonneg (hl : l ∈ Paths.domain) (δ u : ℝ) : 0 ≤ W l δ u :=
  div_nonneg (neg_nonneg.mpr (dq_nonpos δ u)) (D_pos_aux (aux_gt hl δ u).le (q_mem δ u)).le

theorem W_zero (l : ι) (δ : ℝ) (hu : u ∉ Icc (0 : ℝ) 1) : W l δ u = 0 := by
  rw [W, dq_zero δ hu, neg_zero, zero_div]

theorem T_zero (l : ι) (δ : ℝ) (hu : u ∉ Icc (0 : ℝ) 1) : T l δ u = 0 := by
  rw [T, W_zero l δ hu, mul_zero]

theorem q_smooth (δ : ℝ) : ContDiff ℝ ∞ (q δ) := by
  unfold q
  fun_prop

theorem dq_smooth (δ : ℝ) : ContDiff ℝ ∞ (dq δ) := by
  have hs : ContDiff ℝ ∞ (deriv smoothTransition) :=
    (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2
  unfold dq
  fun_prop

theorem root_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (fun u => Paths.profile l (q δ u)) := by
  exact (Paths.smooth hl).comp_contDiff (q_smooth δ) (q_mem δ)

theorem shape_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (shape l δ) := by
  have hx := root_smooth hl δ
  unfold shape
  fun_prop

theorem aux_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (aux l δ) := by
  have hx := root_smooth hl δ
  unfold aux
  fun_prop

theorem W_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (W l δ) := by
  have hq := q_smooth δ
  have hx := aux_smooth hl δ
  have hd := dq_smooth δ
  have hn : ∀ u, aux l δ u ≠ 0 := fun u => by linarith [aux_gt hl δ u]
  have hD : ∀ u, D (aux l δ u) (q δ u) ≠ 0 := fun u =>
    (D_pos_aux (aux_gt hl δ u).le (q_mem δ u)).ne'
  unfold W D at *
  fun_prop (disch := assumption)

theorem T_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (T l δ) := by
  have hq := q_smooth δ
  have hx := aux_smooth hl δ
  have hw := W_smooth hl δ
  have hn : ∀ u, aux l δ u ≠ 0 := fun u => by linarith [aux_gt hl δ u]
  unfold T N
  fun_prop (disch := assumption)

private theorem primitive_smooth {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) (a : ℝ) :
    ContDiff ℝ ∞ (fun u => ∫ v in a..u, F v) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun u => (h.continuous.integral_hasStrictDerivAt a u).hasDerivAt.differentiableAt,
    by rw [show deriv (fun u => ∫ v in a..u, F v) = F from
        funext (Continuous.deriv_integral _ h.continuous a)]; exact h⟩

theorem A_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (A l δ) := (primitive_smooth (W_smooth hl δ) 1).exp

theorem B_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (B l δ) :=
  contDiff_const.mul (primitive_smooth (T_smooth hl δ) 0).exp

theorem rad_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (rad l δ) := (shape_smooth hl δ).mul (B_smooth hl δ)

theorem B_pos (l : ι) (u : ℝ) (hδ : δ < 2) : 0 < B l δ u :=
  mul_pos (sub_pos.mpr hδ) (exp_pos _)

theorem dA (hl : l ∈ Paths.domain) (δ u : ℝ) :
    HasDerivAt (A l δ) (A l δ u * W l δ u) u :=
  ((W_smooth hl δ).continuous.integral_hasStrictDerivAt 1 u).hasDerivAt.exp

theorem dB (hl : l ∈ Paths.domain) (δ u : ℝ) :
    HasDerivAt (B l δ) (B l δ u * T l δ u) u := by
  convert ((T_smooth hl δ).continuous.integral_hasStrictDerivAt 0 u).hasDerivAt.exp.const_mul
    (2-δ) using 1
  · rfl
  unfold B
  ring

def velocity (l : ι) (δ u : ℝ) : ℝ :=
  (Paths.tangent l (q δ u)*dq δ u + width δ + shape l δ u*T l δ u)*B l δ u

theorem drad (hl : l ∈ Paths.domain) (δ u : ℝ) :
    HasDerivAt (rad l δ) (velocity l δ u) u := by
  convert (shape_hasDeriv hl δ u).mul (dB hl δ u) using 1
  · rfl
  unfold velocity
  ring

theorem velocity_pos (hl : l ∈ Paths.domain) (hδ : δ ∈ Ioc (0 : ℝ) (1/4))
    (u : ℝ) : 0 < velocity l δ u := by
  have hw : 0 < width δ := by
    rw [width, charge_eq ⟨hδ.1.le, hδ.2⟩]
    exact sq_pos_of_pos hδ.1
  apply mul_pos _ (B_pos l u (by linarith [hδ.2] : δ < 2))
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have hs : 2 ≤ shape l δ u := by
      rw [← aux_eq_shape l δ hu.1]
      exact (aux_gt hl δ u).le
    have hu' : shape l δ u ≤ Paths.profile l (q δ u) :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr hu.2))
    have hm := ratio_mono (q_mem δ u) (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans hu')) hu'
    have h := Paths.orientation hl (q_mem δ u)
    have hn : Paths.tangent l (q δ u) + shape l δ u * N (shape l δ u) (q δ u) /
        D (shape l δ u) (q δ u) ≤ 0 := by linarith only [hm, h]
    unfold T W
    rw [aux_eq_shape l δ hu.1]
    convert add_pos_of_pos_of_nonneg hw (mul_nonneg_of_nonpos_of_nonpos hn (dq_nonpos δ u))
      using 1
    ring
  · rw [dq_zero δ hu, T_zero l δ hu, mul_zero, mul_zero, zero_add, add_zero]
    exact hw

theorem rad_strictMono (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : StrictMono (rad l δ) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(drad hl δ u).deriv]
  exact velocity_pos hl hδ u

end HawkingRadiation.Layer
