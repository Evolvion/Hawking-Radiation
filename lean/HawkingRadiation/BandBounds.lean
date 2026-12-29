import HawkingRadiation.Minimum
import HawkingRadiation.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A spectral separation without numerical quadrature

A single affine trial radius at λ = 0.59 gives an affine lower bound
for κ and an affine upper bound for 1/D. After removing the positive
denominators the three checks use the nonnegative degree-four Bernstein
basis on [0,1/4]. Tangency then propagates the integrated estimate to
every support in the prescribed interval.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Band

open Support

private def trial (c : ℝ) : ℝ := 139/50 - 9/5*c

private theorem left_mem : (59/100 : ℝ) ∈ Icc (59/100) (63/100) := by norm_num

variable {c l : ℝ}

private theorem certificate (hc : c ∈ Icc (0:ℝ) (1/4)) :
    0 ≤ R (59/100) (trial c) c ∧
    (114/1000 + 96/1000*c) * D (trial c) c ≤ N (trial c) c - 59/100 ∧
    1 ≤ (59/1000 + 146/1000*c) * D (trial c) c := by
  have hx : 0 < trial c := by unfold trial; linarith [hc.2]
  have h₀ := hc.1
  have h₁ := sub_nonneg.mpr hc.2
  have b₀ : 0 ≤ (1/4-c)^4 := by positivity
  have b₁ : 0 ≤ c*(1/4-c)^3 := by positivity
  have b₂ : 0 ≤ c^2*(1/4-c)^2 := by positivity
  have b₃ : 0 ≤ c^3*(1/4-c) := by positivity
  have b₄ : 0 ≤ c^4 := by positivity
  unfold R D N
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> unfold trial <;>
    linarith only [b₀, b₁, b₂, b₃, b₄]

private theorem D_mono {x y : ℝ} (hc : c ∈ Icc (0:ℝ) (1/4)) (hx : 23/10 ≤ x)
    (hy : x ≤ y) : D x c ≤ D y c := by
  have hx0 : 0 < x := by linarith
  have ht := div_le_div_of_nonneg_left (show 0 ≤ 8 * c^2 by positivity) hx0 hy
  have hq : 0 ≤ (y-x)*(4*y+4*x-(5+4*c)) :=
    mul_nonneg (by linarith) (by linarith [hc.2])
  unfold D
  linarith only [ht,hq]

theorem integrand_bounds (hc : c ∈ Icc (0:ℝ) (1/4)) :
    114/1000 + 96/1000*c ≤ kappa (59/100) c ∧
    1 / D (X (59/100) c) c ≤ 59/1000 + 146/1000*c := by
  have hx : 23/10 ≤ trial c := by unfold trial; linarith [hc.2]
  obtain ⟨hr, hk, hg⟩ := certificate hc
  have hX : trial c ≤ X (59/100) c := by
    by_contra! h
    have hu := R_antitone left_mem hc (mem_Ici.mpr (X_mem left_mem hc).1.le)
      (mem_Ici.mpr hx) h
    exact hu.not_ge ((R_X left_mem hc).le.trans hr)
  constructor
  · have hs := supporting left_mem hc (show 1/2 ≤ trial c by linarith)
    apply le_of_mul_le_mul_right _ (show 0 < D (trial c) c by linarith [D_lower hc hx])
    linarith
  · apply (div_le_iff₀ (D_X_pos left_mem hc)).mpr
    exact hg.trans (mul_le_mul_of_nonneg_left (D_mono hc hx hX) (by linarith [hc.1]))

private theorem affine_integral (a b : ℝ) :
    (∫ c in (0:ℝ)..1/4, a + b*c) = a/4 + b/32 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun x : ℝ => b * x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

theorem integrated_bounds :
    63/2000 ≤ K (59/100) (1/4) ∧ G (59/100) (1/4) ≤ 309/16000 := by
  have hc : (0 : ℝ) ≤ 1/4 := by norm_num
  constructor
  · have hb := (continuous_K_integrand left_mem).intervalIntegrable 0 (1/4) (μ := volume)
    have ha : Continuous (fun x : ℝ => 114/1000 + 96/1000*x) := by fun_prop
    have h := intervalIntegral.integral_mono_on hc (ha.intervalIntegrable _ _) hb
      (fun x hx => by rw [charge_eq hx]; exact (integrand_bounds hx).1)
    rw [affine_integral] at h
    exact le_trans (by norm_num) h
  · have hb := (continuous_G_integrand left_mem).intervalIntegrable 0 (1/4) (μ := volume)
    have ha : Continuous (fun x : ℝ => 59/1000 + 146/1000*x) := by fun_prop
    have h := intervalIntegral.integral_mono_on hc hb (ha.intervalIntegrable _ _)
      (fun x hx => by rw [charge_eq hx]; exact (integrand_bounds hx).2)
    rw [affine_integral] at h
    exact le_trans h (by norm_num)

private def G₀ : ℝ := 309/16000
private def J₀ : ℝ := 63/2000 - (41/100) * G₀

theorem coupled_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    G l (1/4) ≤ 309/16000 ∧
    63/2000 - (41/100) * (309/16000) ≤ K l (1/4) + (l-1) * G l (1/4) := by
  have hc : (0:ℝ) ≤ 1/4 := by norm_num
  have hg : G l (1/4) ≤ G (59/100) (1/4) := G_antitone hc left_mem hl hl.1
  have ht := K_tangent left_mem hl hc
  have hm := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-l by linarith [hl.2])
  exact ⟨hg.trans integrated_bounds.2, by linarith [integrated_bounds.1, integrated_bounds.2]⟩

private theorem exp_upper {x : ℝ} (hx : x < 4) :
    exp x ≤ 1 / (1 - x/4)^4 := by
  have h := pow_le_pow_left₀ (show 0 ≤ -x/4 + 1 by linarith)
    (add_one_le_exp (-x/4)) 4
  rw [← exp_nat_mul, show ((4:ℕ) : ℝ)*(-x/4) = -x by norm_num; ring,
    exp_neg, show -x/4 + 1 = 1-x/4 by ring] at h
  rw [one_div]
  exact (le_inv_comm₀ (exp_pos _) (pow_pos (by linarith) 4)).mpr h

private theorem endpoint : exp (-J₀ - G₀) + exp G₀ < 989/500 := by
  apply lt_of_le_of_lt (add_le_add (exp_upper (x := -J₀ - G₀) (by unfold J₀ G₀; norm_num))
    (exp_upper (x := G₀) (by unfold G₀; norm_num)))
  norm_num [J₀, G₀]

private theorem endpoint_mono {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    exp (-J₀-u) + exp u ≤ exp (-J₀-v) + exp v := by
  have hj : 0 ≤ J₀ := by norm_num [J₀, G₀]
  have h := mul_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hv))
    (sub_nonneg.mpr (exp_le_exp.mpr (show -J₀ ≤ u + v by linarith)))
  rw [exp_add] at h
  rw [exp_sub, exp_sub]
  have hu' := exp_pos u
  have hv' := exp_pos v
  field_simp
  linarith

theorem separation (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    0.011 < (2 - mass l) / 4 - ((core l)⁻¹ - 1) / 2 := by
  obtain ⟨hg, hk⟩ := coupled_bounds hl
  have hpos : 0 ≤ G l (1/4) := by
    linarith [(G_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)).1]
  have he : exp (-K l (1/4) - l * G l (1/4)) ≤ exp (-J₀ - G l (1/4)) := by
    rw [exp_le_exp]
    unfold J₀ G₀
    linarith
  have hb := (endpoint_mono hpos hg).trans_lt endpoint
  rw [mass, core, exp_neg, inv_inv]
  linarith

/-- Equation (band comparison) at the analytic mass and lapse, with
no hypotheses involving rounded digits of the optimiser. -/
theorem pointwise (hl : l ∈ Icc (59/100 : ℝ) (63/100)) {k : ℝ} (hk : 0 < k) :
    0.011 * k < Spectrum.correction 2 1 k - Spectrum.correction (mass l) (core l) k :=
  (mul_lt_mul_of_pos_right (separation hl) hk).trans_le
    (Spectrum.band_comparison _ (core_pos l) (core_bounds hl).2.le hk)

end HawkingRadiation.Band
