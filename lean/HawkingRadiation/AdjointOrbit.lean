import HawkingRadiation.Adjoint
import HawkingRadiation.Optical

/-! # The adjoint row in inward optical length

The scalar product with free rotation loses at most twice the radial
distance traversed on the interval. This bound is uniform in the total
phase accumulated in the throat.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {e : Exterior} {k a t d s u ρ : ℝ} {R : ℝ → ℝ}
  {Q : Solution (thermal e t) k (Ioi t)}

def drag (e : Exterior) (t r : ℝ) := e.g r / (t*r)

def Solution.backA (Q : Solution (thermal e t) k (Ioi t)) (a : ℝ)
    (R : ℝ → ℝ) (u : ℝ) := Q.rowA a (t * R u)

def Solution.backB (Q : Solution (thermal e t) k (Ioi t)) (a : ℝ)
    (R : ℝ → ℝ) (u : ℝ) := Q.rowB a (t * R u)

structure Backward (e : Exterior) (t k d s L : ℝ) (R A B : ℝ → ℝ) : Prop where
  orbit : e.Inward t d s R
  ca : ContinuousOn A (Icc 0 s)
  cb : ContinuousOn B (Icc 0 s)
  bounds : ∀ u ∈ Icc 0 s, A u ^ 2 + B u ^ 2 ∈ Icc L 1
  da : ∀ u ∈ Ioo 0 s, HasDerivAt A (-k * B u) u
  db : ∀ u ∈ Ioo 0 s, HasDerivAt B (k * A u - 2*drag e t (R u)*B u) u

theorem Incoming.backward (hi : Incoming Q) (h : e.Inward t d s R)
    (ha : t < a) (hd : t*d ≤ a) :
    Backward e t k d s (Complex.normSq (Q.field a)) R (Q.backA a R) (Q.backB a R) := by
  have ht := h.positive
  have hb (u : ℝ) (hu : u ∈ Icc 0 s) : t*R u ∈ Ioc t a := by
    obtain ⟨hl,hu'⟩ := h.region u hu
    exact ⟨lt_mul_of_one_lt_right ht hl, (mul_le_mul_of_nonneg_left hu' ht.le).trans hd⟩
  have hc := continuousOn_const (c := t) |>.mul h.cont
  have hx (u : ℝ) (hu : u ∈ Ioo 0 s) :
      HasDerivAt (fun v => t*R v) (-e.g (R u)) u := by
    exact ((h.derivative u hu).const_mul t).congr_deriv (by field_simp)
  have he (u : ℝ) : thermal e t (t*R u) = e.g (R u) := by
    rw [thermal, mul_div_cancel_left₀ _ ht.ne']
  refine ⟨h, ?_, ?_, fun u hu => hi.row_bounds ht ha (hb u hu), ?_, ?_⟩
  · intro u hu
    exact (Q.drowA a (hb u hu).1).continuousAt.comp_continuousWithinAt (f := fun x => t * R x) (hc u hu)
  · intro u hu
    exact (Q.drowB a ht (hb u hu).1).continuousAt.comp_continuousWithinAt (f := fun x => t * R x) (hc u hu)
  · intro u hu
    have hg := (e.speed_bounds (h.region u (Ioo_subset_Icc_self hu)).1).1
    apply ((Q.drowA a (hb u (Ioo_subset_Icc_self hu)).1).comp u (hx u hu)).congr_deriv
    rw [he, Solution.backB]
    field_simp
  · intro u hu
    have hr := zero_lt_one.trans (h.region u (Ioo_subset_Icc_self hu)).1
    have hg := (e.speed_bounds (h.region u (Ioo_subset_Icc_self hu)).1).1
    apply ((Q.drowB a ht (hb u (Ioo_subset_Icc_self hu)).1).comp u (hx u hu)).congr_deriv
    rw [he, Solution.backA, Solution.backB, drag]
    field_simp
    ring

namespace Backward

variable {A B : ℝ → ℝ} {L : ℝ} (h : Backward e t k d s L R A B)

theorem mono {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 s))
    (hd : ∀ u ∈ Ioo 0 s, ∃ d, HasDerivAt F d u ∧ 0 ≤ d) :
    MonotoneOn F (Icc 0 s) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hc
  · rw [interior_Icc]
    exact fun u hu => (hd u hu).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu
    obtain ⟨x,hd',hp⟩ := hd u hu
    rwa [hd'.deriv]

include h

theorem abs_B (hu : u ∈ Icc 0 s) : |B u| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith [(h.bounds u hu).2, sq_nonneg (A u)]

theorem approach (hk : 0 < k) (hs : 0 ≤ s) : A 0 - k*s ≤ A s := by
  have hm : MonotoneOn (fun u => A u + k*u) (Icc 0 s) := by
    apply mono (h.ca.add (continuousOn_const.mul (continuousOn_id' _)))
    intro u hu
    refine ⟨_, (h.da u hu).fun_add ((hasDerivAt_id' u).const_mul k), ?_⟩
    nlinarith [(abs_le.mp (h.abs_B (Ioo_subset_Icc_self hu))).2]
  have hx := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  linarith


theorem rotation (hu : u ∈ Icc 0 s) :
    A 0 - 2*(d-1) ≤ A u * cos (k*u) + B u * sin (k*u) := by
  let F v := A v * cos (k*v) + B v * sin (k*v) - 2*R v
  have hm : MonotoneOn F (Icc 0 s) := by
    have hc := h.ca
    have hb := h.cb
    have hr := h.orbit.cont
    apply mono (by unfold F; fun_prop)
    intro x hx
    have hi := Ioo_subset_Icc_self hx
    have hR := (h.orbit.region x hi).1
    have hR₀ := zero_lt_one.trans hR
    have hg := (e.speed_bounds hR).1
    have ht := h.orbit.positive
    have hp : B x * sin (k*x) ≤ 1 := by
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h.abs_B hi)).trans (abs_sin_le_one _))
    have hd := (hasDerivAt_id' x).const_mul k
    refine ⟨_, (((h.da x hx).fun_mul hd.cos).fun_add
      ((h.db x hx).fun_mul hd.sin)).fun_sub ((h.orbit.derivative x hx).const_mul 2), ?_⟩
    unfold drag
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (hp.trans hR.le) hg.le]
  have hx := hm (left_mem_Icc.mpr (hu.1.trans hu.2)) hu hu.1
  simp only [F, mul_zero, cos_zero, sin_zero, mul_one, add_zero, h.orbit.start] at hx
  linarith [(h.orbit.region u hu).1]

theorem loss_point {δ : ℝ} (hδ : 1 - δ ≤ A 0) (hu : u ∈ Icc 0 s) :
    max (1 - cos (2*k*u) - 4*√(2*(δ+2*(d-1)))) 0 ≤ 2 * B u ^ 2 := by
  have hr := h.rotation hu
  have ha := (h.bounds u hu).2
  have hc := sin_sq_add_cos_sq (k*u)
  have he : |B u - sin (k*u)| ≤ √(2*(δ+2*(d-1))) := by
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    linarith [sq_nonneg (A u - cos (k*u))]
  have hf : |B u ^ 2 - sin (k*u)^2| ≤ 2*√(2*(δ+2*(d-1))) := by
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [h.abs_B hu, abs_sin_le_one (k*u)]))
      he (abs_nonneg _) (by norm_num)
  rw [mul_assoc, cos_two_mul]
  exact max_le (by linarith [(abs_le.mp hf).1]) (by positivity)

theorem denergy (hu : u ∈ Ioo 0 s) :
    HasDerivAt (fun v => A v ^ 2 + B v ^ 2) (-4 * drag e t (R u) * B u ^ 2) u := by
  apply (((h.da u hu).fun_pow 2).fun_add ((h.db u hu).fun_pow 2)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end Backward
end HawkingRadiation.Transfer
