import HawkingRadiation.SupportSmooth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The orientation of the saturating layer

The root moves with the charge parameter. Its derivative and the derivative
of the integrated mass together determine the sign of the physical radius.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace HawkingRadiation.Layer

open Support

variable {l c x : ℝ}

/-- The two partial derivatives of the stationary expression. -/
def Rx (l x c : ℝ) : ℝ := -Support.slope l c x x

def Rc (l x c : ℝ) : ℝ := -36-4*l+40/x+16*(l-3)*c/x^2

def Xc (l c : ℝ) : ℝ := -Rc l (X l c) c / Rx l (X l c) c

theorem Rx_neg (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : Rx l (X l c) c < 0 := by
  have hx := (X_mem hl hc).1.le
  exact neg_neg_of_pos (by linarith only [slope_lower hl hc hx hx])

theorem hasDerivAt_R_charge (l x c : ℝ) :
    HasDerivAt (fun v => R l x v) (Rc l x c) c := by
  have hi := hasDerivAt_id' c
  have h := (hi.mul_const (-36-4*l+40/x)).const_add (-8*x^2+(3+l)*(8*x-5))
  convert h.add (((hi.fun_pow 2).const_mul (8*(l-3))).div_const (x^2)) using 1
  · rfl
  unfold Rc
  ring

theorem continuousOn_X_charge (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ContinuousOn (X l) (Icc (0 : ℝ) (1/4)) := by
  have hp : Continuous (fun v : ℝ => (l,v)) := continuous_const.prodMk continuous_id
  have h := continuousOn_X.comp hp.continuousOn
    (show MapsTo (fun v => (l,v)) (Icc (0 : ℝ) (1/4)) params from fun _ hv => ⟨hl, hv⟩)
  simpa only [Function.comp_def] using! h

theorem continuousOn_Xc (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ContinuousOn (Xc l) (Icc (0 : ℝ) (1/4)) := by
  intro c hc
  have hx := continuousOn_X_charge hl c hc
  have hid : ContinuousWithinAt (fun v => v) (Icc (0 : ℝ) (1/4)) c := continuousWithinAt_id
  have h₀ : 0 < X l c := by linarith [(X_mem hl hc).1]
  have hr : Rx l (X l c) c ≠ 0 := (Rx_neg hl hc).ne
  unfold Xc
  have hR : ContinuousWithinAt (fun v => Rx l (X l v) v) (Icc (0 : ℝ) (1/4)) c := by
    have h : ContinuousAt (fun p : ℝ × ℝ => Rx l p.1 p.2) (X l c,c) := by
      unfold Rx Support.slope
      fun_prop (disch := positivity)
    exact h.comp_continuousWithinAt (f := fun v => (X l v,v)) (hx.prodMk hid)
  have hC : ContinuousWithinAt (fun v => -Rc l (X l v) v) (Icc (0 : ℝ) (1/4)) c := by
    have h : ContinuousAt (fun p : ℝ × ℝ => -Rc l p.1 p.2) (X l c,c) := by
      unfold Rc
      fun_prop (disch := positivity)
    exact h.comp_continuousWithinAt (f := fun v => (X l v,v)) (hx.prodMk hid)
  exact hC.div hR hr

theorem hasDerivWithinAt_X (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    HasDerivWithinAt (X l) (Xc l c) (Icc (0 : ℝ) (1/4)) c := by
  let S := Icc (0 : ℝ) (1/4) \ {c}
  have hx := continuousOn_X_charge hl c hc
  have hid : ContinuousWithinAt (fun v => v) (Icc (0 : ℝ) (1/4)) c := continuousWithinAt_id
  have h₀ : 0 < X l c := by linarith [(X_mem hl hc).1]
  have hA : ContinuousWithinAt (fun v => Support.slope l v (X l c) (X l v))
      (Icc (0 : ℝ) (1/4)) c := by
    have h : ContinuousAt (fun p : ℝ × ℝ => Support.slope l p.2 (X l c) p.1) (X l c,c) := by
      unfold Support.slope
      fun_prop (disch := positivity)
    exact h.comp_continuousWithinAt (f := fun v => (X l v,v)) (hx.prodMk hid)
  have hs : 0 < Support.slope l c (X l c) (X l c) :=
    neg_neg_iff_pos.mp (Rx_neg hl hc)
  have hd := (hasDerivAt_R_charge l (X l c) c).hasDerivWithinAt
    (s := Icc (0 : ℝ) (1/4))
  rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field] at hd ⊢
  unfold Xc Rx
  rw [neg_div_neg_eq]
  apply (hd.div ((hA.mono sdiff_subset).tendsto (s := S)) hs.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : v ∈ Icc (0 : ℝ) (1/4) := hv.1
  have hxv := (X_mem hl hv').1
  have he := R_sub l v h₀.ne' (show X l v ≠ 0 by linarith)
  have hp := slope_lower hl hv' (X_mem hl hc).1.le hxv.le
  have hp' : Support.slope l v (X l c) (X l v) ≠ 0 := by linarith only [hp]
  rw [R_X hl hv', sub_zero] at he
  simp only [Pi.div_apply, R_X hl hc, sub_zero, he]
  rw [mul_div_right_comm, mul_div_cancel_right₀ _ hp']

/-- The factor on the right is manifestly positive throughout the search
interval. The extra residual term vanishes on the selected branch. -/
def orientation (x c : ℝ) : ℝ :=
  240*x - 440 + 200/x + c/x*(400-360/x) + 160*c^2/x^3

theorem orientation_identity (l c : ℝ) (hx : x ≠ 0) :
    Dx x c * (x * N x c * Rx l x c - D x c * Rc l x c) =
      D x c * orientation x c +
      R l x c * (x*N x c*(8-16*c^2/x^3) - D x c*(-4+16*c/x^2)) := by
  unfold Dx N Rx Support.slope D Rc orientation R
  field_simp
  ring

theorem orientation_pos (hx : 23/10 < x) (hc : 0 ≤ c) : 0 < orientation x c := by
  have hx0 : 0 < x := by linarith
  have h₁ : 0 < 240*x - 440 := by linarith
  have h₂ : 0 < 400-360/x := sub_pos.mpr ((div_lt_iff₀ hx0).mpr (by linarith))
  unfold orientation
  positivity

theorem radial_identity (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    let x := X l c
    Dx x c / D x c * (x*N x c * Rx l x c - D x c * Rc l x c) = orientation x c := by
  have hx : X l c ≠ 0 := by linarith [(X_mem hl hc).1]
  have h := orientation_identity l c hx
  rw [R_X hl hc, zero_mul, add_zero] at h
  dsimp only
  rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ (D_X_pos hl hc).ne']

/-- The logarithmic radial derivative on the exact curve. -/
def rate (l c : ℝ) : ℝ :=
  Xc l c / X l c + N (X l c) c / D (X l c) c

theorem rate_neg (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : rate l c < 0 := by
  have hx := (X_mem hl hc).1
  have hx0 : 0 < X l c := by linarith
  have hd := D_X_pos hl hc
  have hr := Rx_neg hl hc
  have hd' : 0 < Dx (X l c) c := by linarith [Dx_lower hc hx.le]
  have h := radial_identity hl hc
  dsimp only at h
  have hpos := orientation_pos hx hc.1
  rw [← h] at hpos
  have hsign := pos_of_mul_pos_right hpos (div_pos hd' hd).le
  unfold rate Xc
  apply neg_of_mul_pos_left _ (show X l c * D (X l c) c * Rx l (X l c) c < 0 from
    mul_neg_of_pos_of_neg (mul_pos hx0 hd) hr).le
  convert hsign using 1
  field_simp [hr.ne]
  ring

end HawkingRadiation.Layer
