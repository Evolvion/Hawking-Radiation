import HawkingRadiation.FreedomCoreData
import HawkingRadiation.FreedomWall

/-! # Exact change of frequency and length at a common exterior -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {g f : ℝ → ℝ} {a s t k C : ℝ}

structure Scale (g f : ℝ → ℝ) (t s a C : ℝ) : Prop where
  left : 0 < t
  right : 0 < s
  factor : 0 < C
  lo : t < a
  hi : s < a/C
  agree : ∀ x, a ≤ x → g x = f (x/C)

namespace Scale

variable (h : Scale g f t s a C)

theorem mapped (h : Scale g f t s a C) {x : ℝ} (hx : a ≤ x) : s < x/C :=
  h.hi.trans_le (div_le_div_of_nonneg_right hx h.factor.le)

def restrict (h : Scale g f t s a C) (w : Wave g k (Ioi t)) : Wave g k (Ici a) where
  u := w.u
  v := w.v
  du hx := w.du (h.lo.trans_le hx)
  dflux hx := w.dflux (h.lo.trans_le hx)

def scaled (h : Scale g f t s a C) (w : Wave f (k*C) (Ioi s)) : Wave g k (Ici a) where
  u x := w.u (x/C)/C
  v x := w.v (x/C)/C
  du := by
    intro x hx
    have hc := h.factor
    refine (((w.du (h.mapped hx)).comp x ((hasDerivAt_id' x).div_const C)).div_const C).congr_deriv ?_
    rw [h.agree x hx]
    field_simp
  dflux := by
    intro x hx
    have hc := h.factor
    have hd := ((w.dflux (h.mapped hx)).comp x ((hasDerivAt_id' x).div_const C)).const_mul C
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y
      simp only [Function.comp_apply]
      field_simp
    · rw [h.agree x hx]
      field_simp

theorem reduced_eq (h : Scale g f t s a C) (w : Wave g k (Ioi t)) (z : Wave f (k*C) (Ioi s))
    (hu : w.u a = z.u (a/C)/C) (hv : w.v a = z.v (a/C)/C) {x : ℝ} (hx : a ≤ x) :
    w.freeEnergy x = z.freeEnergy (x/C) := by
  have hh := (h.restrict w).eq_of_data (h.scaled z) (convex_Ici a)
    (Ici_subset_Ioi.mpr (h.left.trans h.lo)) (mem_Ici.mpr le_rfl) hx hu hv
  have hc := h.factor
  simp only [restrict,scaled] at hh
  unfold Wave.freeEnergy Wave.Y Wave.Z
  rw [hh.1,hh.2,h.agree x hx]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Scale
end HawkingRadiation.Freedom
