import HawkingRadiation.ColdWallDilation

/-! # A bound for the absolute speed derivative with a retained gain -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

def reward (x y : ℝ) := max (1.8*x-0.4) (0.2*x+1.2*min x y)
def ψ (A g : ℝ) := 1.2+(1-0.8*A)*g
def cap (x : ℝ) := 1.2+x-0.8*x^2

variable {r x y X Y : ℝ}

theorem reward_mono (hx : x ≤ X) (hy : y ≤ Y) : reward x y ≤ reward X Y := by
  exact max_le_max (by linarith) (by linarith [min_le_min hx hy])

theorem reward_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ reward x y :=
  le_max_of_le_right (by have := le_min hx hy; positivity)

theorem reward_upper (hx : x ≤ 1) (y : ℝ) : reward x y ≤ 1.4*x :=
  max_le (by linarith) (by linarith [min_le_left x y])

theorem cap_upper (x : ℝ) : cap x ≤ 1.5125 := by
  unfold cap
  nlinarith [sq_nonneg (x-0.625)]

theorem ψ_cap {a : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) : ψ a x ≤ cap x := by
  unfold ψ cap
  nlinarith

theorem ψ_lower {a : ℝ} (hx : 0 ≤ x) (ha : a ≤ 1) : 1.2+0.2*x ≤ ψ a x := by
  unfold ψ
  nlinarith

variable (e : Exterior)

theorem g_le_A (hr : 1 < r) : e.g r ≤ e.A r :=
  mul_le_of_le_one_right (e.A_pos hr.le).le (e.f_lt_one hr.le).le

theorem retained (hr : 1 < r) :
    reward (e.g r) (e.g (1.5*r)) + |speedRate e r| ≤
      ψ (e.A r) (e.g r) - (speedRate e r-0.8*e.A r*J e r) := by
  have ha := e.A_pos hr.le
  have hu := e.lapse_le_one hr.le
  have hg := (e.speed_bounds hr).1
  have hA := g_le_A e hr
  have hh := speed_upper e hr
  have hv : speedRate e r ≤ J e r :=
    sub_le_self _ (mul_nonneg (e.f_pos hr).le (lapseRate_nonneg e hr))
  have hl := reward_upper (hA.trans hu) (e.g (1.5*r))
  by_cases hj : 0 ≤ J e r
  · have he : |speedRate e r| + speedRate e r ≤
        (2-0.8*e.A r)*Δ e r + 0.8*e.A r*J e r := by
      rcases le_total 0 (speedRate e r) with h|h
      · rw [abs_of_nonneg h]
        linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2-0.8*e.A r by linarith),
          mul_le_mul_of_nonneg_left hv (show 0 ≤ 0.8*e.A r by positivity)]
      rw [abs_of_nonpos h,neg_add_cancel]
      have hδ : 0 ≤ Δ e r := sub_nonneg.mpr hA
      have hd : 0 ≤ 2-0.8*e.A r := by linarith
      positivity
    unfold Δ at he
    unfold ψ
    linarith only [he,hl,mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 1.2-0.8*e.A r+1.6*e.g r by linarith)]
  have he := ψ_lower hg.le hu
  have hj' := lt_of_not_ge hj
  have hb : J e r ≤ e.A r*J e r := by nlinarith
  have hf := j_lower e hr
  unfold Δ at hf
  rw [abs_of_nonpos (hv.trans hj'.le),reward,← le_sub_iff_add_le,
    max_le_iff]
  constructor
  · linarith
  linarith [j_dilation e hr,min_le_right (e.g r) (e.g (1.5*r))]

end HawkingRadiation.Uniform.ColdWall
