import HawkingRadiation.CalibrationBounds
import HawkingRadiation.LayerAttainment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # A numerical separation independent of quadrature

A single support gives a global lower bound by tangency. The same
support gives an attainable upper bound by convexity. The width of
the enclosure below reflects one polynomial certificate over the
entire integration interval.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support

namespace Enclosure

def coeff := seriesMoment / (2*π)

theorem coeff_bounds : coeff ∈ Icc (1.916097 : ℝ) 1.916131 := by
  rw [coeff, mem_Icc, le_div_iff₀ (by positivity : 0 < 2*π),
    div_le_iff₀ (by positivity : 0 < 2*π)]
  constructor <;> linarith [seriesMoment_bounds.1, seriesMoment_bounds.2, pi_gt_d6, pi_lt_d6]

private def total (b x y : ℝ) := b*exp x + (3-b)*exp y

private theorem total_eq (l : ℝ) :
    cost seriesMoment (mass l) (core l) / (4*π) =
      total coeff (-K l (1/4) - l*G l (1/4)) (G l (1/4)) := by
  rw [cost, core, mass, exp_neg, div_inv_eq_mul, total, coeff]
  field_simp
  ring

private theorem total_anti {b c x y : ℝ} (h : b ≤ c) (hxy : x ≤ y) :
    total c x y ≤ total b x y := by
  unfold total
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (exp_le_exp.mpr hxy))]

private theorem ex_low : 0.95827546 ≤ exp (-0.04262) ∧ 1.01829534 ≤ exp 0.01813 := by
  have h₁ := (abs_le.mp (exp_bound (by norm_num : |(-0.04262:ℝ)| ≤ 1) (by decide : 0 < 6))).1
  have h₂ := (abs_le.mp (exp_bound (by norm_num : |(0.01813:ℝ)| ≤ 1) (by decide : 0 < 6))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₁ h₂
  constructor <;> linarith

private theorem tangent {x z b : ℝ} (hb : b ≤ exp z) (hx : 0 ≤ 1 + x-z) :
    b*(1+x-z) ≤ exp x := by
  have h := mul_le_mul hb (show 1+x-z ≤ exp (x-z) by linarith [add_one_le_exp (x-z)])
    hx (exp_pos z).le
  rwa [← exp_add, add_sub_cancel] at h

theorem G_range {l : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    G l (1/4) ∈ Icc (0.0125:ℝ) 0.0193125 := by
  constructor
  · linarith [(G_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)).1]
  · linarith [(Band.coupled_bounds hl).1]

private theorem lower : 2.93987 < sigmaStar := by
  rw [sigmaStar, muStar, AStar, total_eq]
  let X := -K lStar (1/4) - lStar * G lStar (1/4)
  have hg := G_range lStar_mem
  have hx : -0.031728 - 0.601 * G lStar (1/4) ≤ X := by
    have ht := K_tangent lStar_mem mem (show (0:ℝ) ≤ 1/4 by norm_num)
    have hu := K_enclosed.2
    unfold L at ht hu
    unfold X
    linarith only [ht, hu]
  have hx' : X ≤ 0 := by
    have hl : 0 ≤ lStar := by linarith [lStar_mem.1]
    unfold X
    linarith [(K_bounds lStar_mem (show (0:ℝ) ≤ 1/4 by norm_num)).1,
      mul_nonneg hl (show 0 ≤ G lStar (1/4) by linarith [hg.1])]
  refine lt_of_lt_of_le ?_ (total_anti coeff_bounds.2
    (show X ≤ G lStar (1/4) by linarith [hg.1]))
  have h₁ := tangent ex_low.1 (x := X) (by linarith [hg.2])
  have h₂ := tangent ex_low.2 (x := G lStar (1/4)) (by linarith [hg.1])
  unfold total
  linarith only [h₁,h₂,hg.1,hx]


private def major (g : ℝ) := total 1.916097 (-0.0317239 - 0.601*g) g

private theorem major_convex : ConvexOn ℝ univ major := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb he
  let f (z : ℝ) := -0.0317239 - 0.601*z
  have hx := convexOn_exp.2 (mem_univ (f x)) (mem_univ (f y)) ha hb he
  have hy := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb he
  simp only [smul_eq_mul] at hx hy ⊢
  have hf : f (a*x + b*y) = a*f x + b*f y := by unfold f; linarith
  change total 1.916097 (f (a*x + b*y)) (a*x + b*y) ≤ a*total 1.916097 (f x) x +
    b*total 1.916097 (f y) y
  rw [hf]
  unfold total
  linarith only [hx, hy]

private theorem major_endpoints : major 0.016875 < 2.93989 ∧ major 0.0193125 < 2.93989 := by
  have h (x : ℝ) (hx : |x| ≤ 1) := (abs_le.mp (exp_bound hx (by decide : 0 < 6))).2
  have h₁ := h (-0.0317239 - 0.601*0.016875) (by norm_num)
  have h₂ := h 0.016875 (by norm_num)
  have h₃ := h (-0.0317239 - 0.601*0.0193125) (by norm_num)
  have h₄ := h 0.0193125 (by norm_num)
  unfold major total
  norm_num [Finset.sum_range_succ, Nat.factorial] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

private theorem upper : sigmaStar < 2.93989 := by
  have hh := Layer.smooth_minimum.2
    (show Spectrum.powerSlope (mass L) (core L) ∈
      (fun z : ℝ × ℝ => Spectrum.powerSlope z.1 z.2) '' Layer.smoothPairs from
        ⟨(mass L,core L),Layer.curve_attained mem,rfl⟩)
  rw [slope_eq_cost, total_eq] at hh
  have hg : G L (1/4) ∈ Icc (0.016875:ℝ) 0.0193125 := ⟨G_lower,(G_range mem).2⟩
  have hm := major_convex.le_max_of_mem_Icc (mem_univ _) (mem_univ _) hg
  have hx : -K L (1/4) - L*G L (1/4) ≤ -0.0317239 - 0.601*G L (1/4) := by
    have hu := K_enclosed.1
    unfold L at hu ⊢
    linarith
  refine lt_of_le_of_lt (hh.trans ((total_anti coeff_bounds.1
    (show -K L (1/4) - L*G L (1/4) ≤ G L (1/4) by linarith [hg.1])).trans ?_))
    (hm.trans_lt (max_lt major_endpoints.1 major_endpoints.2))
  unfold major total
  linarith only [exp_le_exp.mpr hx]

end Enclosure

theorem sigmaStar_enclosure : 2.93987 < sigmaStar ∧ sigmaStar < 2.93989 :=
  ⟨Enclosure.lower, Enclosure.upper⟩

/-- Percentage reduction of the linear coefficient relative to the
charged family. The factor 100 converts the fraction to percent. -/
theorem reduction_percent :
    2.0035 < 100 * (3 - sigmaStar)/3 ∧ 100 * (3 - sigmaStar)/3 < 2.0045 := by
  constructor <;> linarith [sigmaStar_enclosure.1, sigmaStar_enclosure.2]

theorem quantile_enclosure {x : ℝ} (hx : 0 < x) :
    0.979 < Spectrum.quantileSlope muStar AStar x ∧
      Spectrum.quantileSlope muStar AStar x < 0.989 := by
  refine ⟨?_, by linarith [lower_quantiles hx]⟩
  have hd : 0 < Spectrum.delta muStar AStar := div_pos (sub_pos.mpr muStar_lt) (by norm_num)
  have h := mul_lt_mul_of_pos_left (Spectrum.R_bounds hx).2 hd
  have hc : Spectrum.powerSlope muStar AStar = sigmaStar := slope_eq_cost _ _
  rw [Spectrum.powerSlope] at hc
  rw [Spectrum.quantileSlope]
  simp only [div_eq_mul_inv] at hc ⊢
  linarith [sigmaStar_enclosure.1]

end HawkingRadiation
