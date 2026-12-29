import HawkingRadiation.StabilityOuterScore
import HawkingRadiation.FixedEqualityStress

/-! # Controlling the actual pressure beyond the layer

A point in the final unit interval has small radial stress by the mass
equation. The two monotonicity estimates propagate that bound across
the whole exterior, without a pointwise bound on the matter density.
-/

open Filter MeasureTheory Real Set
noncomputable section

namespace HawkingRadiation.Stability.Outer
open Fixed

variable {e : Exterior} {ρ η r : ℝ}

theorem dilute_point (hρ : 60 ≤ ρ)
    (hu : e.M ρ - e.M (ρ-1) ≤ 3*η) :
    ∃ r ∈ Icc (6:ℝ) ρ, |B e r| ≤ 3*ρ^2*η := by
  have hr : 1 < ρ-1 := by linarith
  obtain ⟨r,hr',hh⟩ := exists_hasDerivAt_eq_slope e.M (fun t => 2*e.E t)
    (show ρ-1 < ρ by linarith)
    (fun _ hx => (e.dM (hr.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => e.dM (hr.trans hx.1))
  rw [sub_sub_cancel,div_one] at hh
  have hp := hr.trans hr'.1
  have hr₀ := zero_lt_one.trans hp
  have hq : |e.Q r| ≤ 3*η := by
    rw [Exterior.Q,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [e.radial hp.le,hh,hu]
  refine ⟨r,⟨by linarith [hr'.1],hr'.2.le⟩,?_⟩
  rw [B,Exterior.W,abs_mul,abs_mul,abs_of_pos (e.A_pos hp.le),abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_of_le_one_left (by positivity) (e.lapse_le_one hp.le)).trans ?_
  exact (mul_le_mul (pow_le_pow_left₀ hr₀.le hr'.2.le 2) hq
    (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem pressure_coeff (e : Exterior) (hr : r ∈ Icc (6:ℝ) ρ) :
    -(4*ρ^2) ≤ C e r ∧ C e r ≤ 4*ρ^2 := by
  have hr₀ : 0 ≤ r := by linarith [hr.1]
  have hr₁ : 1 ≤ r := by linarith [hr.1]
  have hm := zero_le_one.trans (e.mass_ge_one hr₁)
  have hu : e.M r ≤ r := by
    rw [Exterior.M]
    linarith only [mul_nonneg hr₀ (e.f_nonneg hr₁)]
  unfold C
  have ht := pow_le_pow_left₀ hr₀ hr.2 2
  exact ⟨by linarith only [ht,mul_nonneg hr₀ hm],
    by linarith only [ht,mul_le_mul_of_nonneg_left hu hr₀,sq_nonneg ρ]⟩

theorem lower_mono (e : Exterior) (ρ : ℝ) :
    MonotoneOn (fun r => B e r + 4*ρ^2*e.A r) (Icc (6:ℝ) ρ) := by
  apply Fixed.mono
  intro r hr
  have hp : 1 < r := by linarith [hr.1]
  have hd := (e.dA hp).differentiableAt.hasDerivAt
  refine ⟨_,(dB e hp).fun_add (hd.const_mul (4*ρ^2)),?_⟩
  have hr₀ := zero_lt_one.trans hp
  have hA := e.A_pos hp.le
  have hv := e.V_nonneg hp.le
  linarith only [mul_le_mul_of_nonneg_right (pressure_coeff e hr).1 (dA_nn e hp),
    show 0 ≤ 2*r*e.A r*e.V r by positivity]

theorem upper_mono (e : Exterior) (ρ : ℝ) :
    MonotoneOn (fun r => 4*ρ^2*e.A r + 4*ρ*e.M r - B e r) (Icc (6:ℝ) ρ) := by
  apply Fixed.mono
  intro r hr
  have hp : 1 < r := by linarith [hr.1]
  have hd := (e.dA hp).differentiableAt.hasDerivAt
  refine ⟨_,((hd.const_mul (4*ρ^2)).fun_add ((e.dM hp).const_mul (4*ρ))).fun_sub (dB e hp),?_⟩
  have hr₀ := zero_lt_one.trans hp
  have hA := e.A_pos hp.le
  have hv := e.V_nonneg hp.le
  have hv' : e.V r ≤ 4*e.E r := by
    unfold Exterior.V
    linarith only [(abs_le.mp (e.tangential hp.le)).1]
  have hc : r*e.A r ≤ ρ :=
    (mul_le_of_le_one_right hr₀.le (e.lapse_le_one hp.le)).trans hr.2
  have hv'' := mul_le_mul hc hv' hv (hr₀.le.trans hr.2)
  linarith only [hv'',mul_le_mul_of_nonneg_right (pressure_coeff e hr).2 (dA_nn e hp)]

theorem lapse_span (h : 1-e.A 6 ≤ 10000*η) {x y : ℝ} (hx : 6 ≤ x) (hy : 6 ≤ y) :
    e.A y-e.A x ≤ 10000*η := by
  have hm := e.lapse_mono (by norm_num : (6:ℝ) ∈ Ici (1:ℝ)) (by linarith : 1 ≤ x) hx
  linarith only [h,hm,e.lapse_le_one (by linarith : 1 ≤ y)]

theorem mass_loss (hρ : 60 ≤ ρ) (hη : 0 ≤ η) (hA : 1/2 ≤ e.A 6)
    (ha : 1-e.A 6 ≤ 10000*η) (hg : e.Mg ρ - e.L 6 (e.Z 6) ≤ 3*η)
    (hr : r ∈ Icc (6:ℝ) ρ) (hb : |B e r| ≤ 3*ρ^2*η) :
    e.Mg ρ - e.M 6 ≤ 20000*ρ^2*η := by
  have hh := lower_mono e ρ (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  have hm : B e 6 ≤ 40003*ρ^2*η := by
    have hu := mul_le_mul_of_nonneg_left (lapse_span ha le_rfl hr.1)
      (sq_nonneg ρ)
    dsimp only at hh
    linarith only [hu,hh,(abs_le.mp hb).2]
  have hz : e.Z 6 ≤ 80006*ρ^2*η := by
    rw [Exterior.Z]
    refine (min_le_right _ _).trans (max_le (by positivity) ?_)
    apply le_of_mul_le_mul_left _ (e.A_pos (by norm_num : (1:ℝ) ≤ 6))
    unfold B at hm
    linarith only [hm,mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ ρ^2*η)]
  have he : η ≤ ρ^2*η := le_mul_of_one_le_left hη (one_le_pow₀ (by linarith))
  rw [Exterior.L] at hg
  linarith only [he,hg,hz,hη]

end HawkingRadiation.Stability.Outer
