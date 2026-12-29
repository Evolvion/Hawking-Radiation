import HawkingRadiation.ColdWallVariation

/-! # A sharp bound for the reduced field at low frequencies -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

def shear (x : ℝ) := 1.3+x/2

theorem shear_sq {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (Y Z : ℝ) :
    (1.2*Y)^2 + (1.2*Z-x*Y)^2 ≤ shear x ^ 2 * (Y^2 + Z^2) := by
  let d := shear x
  have hp : 0 < d := by unfold d shear; positivity
  have hh : 0 ≤ d+x := by unfold d shear; linarith
  have hl : 0 ≤ d^2-1.2^2-x*d := by unfold d shear; nlinarith
  apply le_of_mul_le_mul_left _ hp
  apply sub_nonneg.mp
  rw [show d*(shear x^2*(Y^2+Z^2)) - d*((1.2*Y)^2+(1.2*Z-x*Y)^2) =
    x*(1.2*Y+d*Z)^2+(d^2-1.2^2-x*d)*((d+x)*Y^2+d*Z^2) by dsimp [d]; ring]
  exact add_nonneg (by positivity) (mul_nonneg hl (by positivity))

theorem exp_seven : 1.8*exp (7/12) < 3.23 := by
  have h := (abs_le.mp (exp_bound (by norm_num : |(7:ℝ)/12| ≤ 1) (by decide : 0 < 8))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem shear_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    shear x ^ 2 * exp (cap x/1.2) ≤ 3.23^2 := by
  have hl : shear x ≤ 1.8*exp (-(1-x)/4) := by
    unfold shear
    linarith [add_one_le_exp (-(1-x)/4)]
  have he : shear x * exp (cap x/2.4) ≤ 3.23 := by
    refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans (le_trans ?_ exp_seven.le)
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    unfold cap
    apply sub_nonneg.mp
    convert div_nonneg (sq_nonneg (1-x)) (by norm_num : (0:ℝ) ≤ 3) using 1
    ring
  rw [show cap x/1.2 = cap x/2.4 + cap x/2.4 by ring,exp_add,← sq,← mul_pow]
  exact pow_le_pow_left₀ (by unfold shear; positivity) he 2

variable {e : Exterior} {k t b : ℝ} {P : Solution (thermal e t) k (Ioi t)}

theorem shear_energy (hk : 0 < k) (hc : t < 1.2/k) (ht : 0 < t)
    (w : Wave (thermal e t) k (Ioi t)) :
    k^2*(1.2/k)^4*w.energy (1.2/k) ≤
      shear (thermal e t (1.2/k)) ^ 2 * w.freeEnergy (1.2/k) := by
  have hg := thermal_speed e ht
  refine le_trans (le_of_eq ?_) (shear_sq (hg.pos hc).le (hg.le hc) (w.Y _) (w.Z _))
  unfold Wave.Y Wave.Z Wave.energy
  field_simp
  ring

theorem row_sharp (ho : Outgoing P) (ht : 0 < t) (hk : 0 < k) (hb : t < b)
    (hkb : k*b ≤ 1.2) : k^2*b^4*Complex.normSq (P.field b) ≤ 3.23^2 := by
  let c := 1.2/k
  have hbc : b ≤ c := (le_div_iff₀ hk).mpr (by linarith)
  have hc := hb.trans_le hbc
  have hg := thermal_speed e ht
  have hv : tail (thermal e t) c/k ≤ cap (thermal e t c)/1.2 := by
    refine (div_le_div_of_nonneg_right (tail_cap e ht hc) hk.le).trans ?_
    unfold c
    field_simp
    exact le_rfl
  have he (x y : ℝ) : k^2*b^4*(P.mix x y).energy b ≤ 3.23^2*(x^2+y^2) := by
    have hm := (P.mix x y).inward_contraction (convex_Ioi t) (Ioi_subset_Ioi ht.le) hb hc hbc
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg k)).trans ?_
    rw [← mul_assoc]
    refine (shear_energy hk hc ht _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ho.mix_upper hg hk hc x y) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv) (sq_nonneg _)).trans
      (shear_exp (hg.pos hc).le (hg.le hc))
  let d := Complex.normSq (P.field b)
  rcases (Complex.normSq_nonneg (P.field b)).eq_or_lt with hd | hd
  · rw [← hd, mul_zero]; positivity
  apply le_of_mul_le_mul_right _ hd
  have h₁ := he (P.field b).re (P.field b).im
  rw [P.mix_energy, show dot (P.field b) (P.field b).re (P.field b).im = d by
    simp [dot, d, Complex.normSq_apply],
    show (P.field b).re ^ 2 + (P.field b).im ^ 2 = d by simp [sq, d, Complex.normSq_apply]] at h₁
  rw [mul_assoc _ (Complex.normSq _)]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg (sq_nonneg k) (by positivity))).trans (by simpa only [sq] using h₁)

end HawkingRadiation.Uniform.ColdWall
