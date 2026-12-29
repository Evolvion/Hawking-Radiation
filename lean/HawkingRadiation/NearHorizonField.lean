import HawkingRadiation.NearHorizonProfile

/-! # Field equations for the smoothed near-horizon jump -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.NearHorizon

variable {ε r : ℝ}

theorem smooth_A (ε : ℝ) : ContDiff ℝ ∞ (A ε) := by unfold A; fun_prop

theorem dA (ε r : ℝ) : HasDerivAt (A ε) (deriv (A ε) r) r :=
  ((smooth_A ε).differentiable (by simp) r).hasDerivAt

theorem smooth_W (ε : ℝ) : ContDiff ℝ ∞ (W ε) := by
  have ha := smooth_A ε
  have hn : ∀ r, A ε r ≠ 0 := fun r => (A_pos ε r).ne'
  unfold W charge
  fun_prop (disch := exact hn _)

theorem smooth_source (ε : ℝ) : ContDiffOn ℝ ∞ (source ε) (Ioi 0) :=
  ((smooth_A ε).contDiffOn.pow 2).mul (contDiffOn_const.sub
    ((smooth_W ε).contDiffOn.div (contDiffOn_id.pow 2)
      (fun _ hr => (pow_pos (mem_Ioi.mp hr) _).ne')))

theorem dK (ε : ℝ) (hr : 0 < r) : HasDerivAt (K ε) (source ε r) r :=
  Freedom.Inner.dquad (smooth_source ε) hr

theorem smooth_H (ε : ℝ) : ContDiffOn ℝ ∞ (H ε) (Ioi 0) :=
  (Freedom.Inner.smooth_quad (smooth_source ε)).div ((smooth_A ε).contDiffOn.pow 2)
    (fun _ _ => (sq_pos_of_pos (A_pos _ _)).ne')

theorem smooth_fields (ε : ℝ) :
    ContDiffOn ℝ ∞ (f ε) (Ioi 0) ∧ ContDiffOn ℝ ∞ (E ε) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (P ε) (Ioi 0) ∧ ContDiffOn ℝ ∞ (S ε) (Ioi 0) := by
  have hr : ∀ r ∈ Ioi (0:ℝ), r ≠ 0 := fun _ h => (mem_Ioi.mp h).ne'
  have hu : ContDiffOn ℝ ∞ (u ε) (Ioi 0) :=
    (contDiff_infty_iff_deriv.mp (smooth_A ε)).2.contDiffOn.div
      (smooth_A ε).contDiffOn (fun _ _ => (A_pos _ _).ne')
  have hq : ContDiffOn ℝ ∞ (Q ε) (Ioi 0) :=
    (smooth_W ε).contDiffOn.div (contDiffOn_id.pow 2)
      (fun _ h => (pow_pos (mem_Ioi.mp h) _).ne')
  have he : ContDiffOn ℝ ∞ (E ε) (Ioi 0) :=
    (hq.div_const 2).add ((smooth_H ε).mul hu)
  have hn : ContDiffOn ℝ ∞ (N ε) (Ioi 0) :=
    ((((contDiffOn_const.mul contDiffOn_id).mul (smooth_H ε)).sub
      (contDiffOn_const.div ((smooth_A ε).contDiffOn.pow 2)
        (fun _ _ => (sq_pos_of_pos (A_pos _ _)).ne'))).add contDiffOn_const).sub
        (contDiffOn_id.pow 2)
  exact ⟨(smooth_H ε).div contDiffOn_id hr,he,hq.neg.div_const 2,
    he.sub ((hn.mul hu).div (contDiffOn_const.mul contDiffOn_id)
      (fun x hx => mul_ne_zero (by norm_num) (hr x hx)))⟩

theorem dW (ε r : ℝ) : HasDerivAt (W ε)
    ((R^2 - 5*R*C/(A ε r)^2 - W ε r)*u ε r) r := by
  have ha := A_pos ε r
  have hb := a_pos
  refine ((((hasDerivAt_const _ (a*q)).fun_add (((dA ε r).sub_const a).mul_const (R^2))).fun_add
    ((((hasDerivAt_const _ (1:ℝ)).fun_div (dA ε r) ha.ne').sub_const (1/a)).const_mul
      (5*R*C))).fun_div (dA ε r) ha.ne').congr_deriv ?_
  unfold W charge u
  field_simp
  ring

theorem dH (ε : ℝ) (hr : 0 < r) :
    HasDerivAt (H ε) (1-Q ε r-2*H ε r*u ε r) r := by
  have ha := A_pos ε r
  refine ((dK ε hr).fun_div ((dA ε r).fun_pow 2) (sq_pos_of_pos ha).ne').congr_deriv ?_
  simp only [source,Q,H,u,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

theorem metric_deriv (ε : ℝ) (hr : 0 < r) :
    HasDerivAt (f ε) ((1-f ε r-2*E ε r)/r) r := by
  refine ((dH ε hr).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
  unfold f E
  field_simp
  ring

theorem lapse_deriv (ε : ℝ) (hr : 0 < r) (hf : 0 < f ε r) :
    HasDerivAt (A ε) (A ε r*((E ε r+P ε r)/f ε r)/r) r := by
  refine (dA ε r).congr_deriv ?_
  have ha := A_pos ε r
  have hh : 0 < H ε r := (div_pos_iff_of_pos_right hr).mp hf
  unfold E P f u
  field_simp
  ring

theorem pressure_deriv (ε : ℝ) (hr : 0 < r) (hf : 0 < f ε r) :
    HasDerivAt (P ε)
      ((2*S ε r - ((E ε r+P ε r)/f ε r) * (1-f ε r+2*P ε r)/2)/r) r := by
  refine ((((dW ε r).fun_div ((hasDerivAt_id' r).fun_pow 2) (sq_pos_of_pos hr).ne').neg).div_const
    2).congr_deriv ?_
  have ha := A_pos ε r
  have hh : 0 < H ε r := (div_pos_iff_of_pos_right hr).mp hf
  simp only [S,N,E,P,f,Q,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

end HawkingRadiation.NearHorizon
