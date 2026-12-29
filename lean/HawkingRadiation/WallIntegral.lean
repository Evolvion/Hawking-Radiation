import HawkingRadiation.Scattering
import HawkingRadiation.FlatIntegral
import HawkingRadiation.RetainedLoss
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Schwarzschild wall integral

The reflecting energy identity admits a common integrable bound, even
as the reflecting radius shrinks to zero. This also gives a uniform
bound on the outgoing density at every frequency.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer.Schwarzschild

variable {a k m r : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}

def costIntegral (w : Wave (schwarzschild m) k (Ioi m)) (a : ℝ) :=
  ∫ r in Ioi a, weight w r

def majorant (k r : ℝ) := (16 * k^2 + 3) * (1 + r^2)⁻¹

theorem majorant_integral (k : ℝ) :
    (∫ r in Ioi (0 : ℝ), majorant k r) = (16*k^2 + 3) * (π/2) := by
  unfold majorant
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]

theorem majorant_integrable (k : ℝ) : IntegrableOn (majorant k) (Ioi 0) := by
  by_contra hn
  have he := majorant_integral k
  rw [integral_undef hn] at he
  exact (by positivity : 0 < (16*k^2 + 3) * (π/2)).ne he

theorem weight_top (hw : Reflecting w a) (hm : 0 ≤ m) (ha : m < a) (hr : a ≤ r) :
    weight w r * r^2 ≤ 3 := by
  have hr₀ := (hm.trans_lt ha).trans_le hr
  have hu : 0 ≤ 1 - w.u r ^ 2 := by
    linarith [hw.field_le_one (speed hm) ha hr, sq_nonneg (w.v r)]
  rw [weight, div_mul_cancel₀ _ (by positivity : r^2 ≠ 0)]
  exact (mul_le_mul_of_nonneg_right (sub_le_self 3
    (by positivity : 0 ≤ 4*m/r)) hu).trans (by nlinarith [sq_nonneg (w.u r)])

theorem weight_bound (hw : Reflecting w a) (hm : 0 ≤ m) (ha : m < a)
    (hs : 4*m ≤ 3*a) (hk : 0 < k) (hr : a ≤ r) :
    weight w r ≤ majorant k r := by
  have hr₀ := (hm.trans_lt ha).trans_le hr
  have hg (x : ℝ) (hx : x ∈ Icc a r) : 1/4 ≤ schwarzschild m x := by
    have hx₀ := (hm.trans_lt ha).trans_le hx.1
    have hx' : m / x ≤ 3/4 := (div_le_iff₀ hx₀).mpr (by linarith [hx.1])
    unfold schwarzschild
    linarith
  have hφ := hw.field_lower (speed hm) hk ha (by norm_num) hg (right_mem_Icc.mpr hr)
  have hu : 0 ≤ 1 - w.u r ^ 2 := by
    linarith [hw.field_le_one (speed hm) ha hr, sq_nonneg (w.v r)]
  have he : weight w r ≤ 16*k^2 := by
    rw [weight, div_le_iff₀ (by positivity : 0 < r^2)]
    refine (mul_le_mul_of_nonneg_right (sub_le_self 3 (by positivity : 0 ≤ 4*m/r)) hu).trans ?_
    norm_num at hφ
    linarith [sq_nonneg (w.u r - 1)]
  rw [majorant, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + r^2)]
  linarith only [he, weight_top hw hm ha hr]

theorem weight_integrable (hw : Reflecting w a) (hm : 0 ≤ m) (ha : m < a)
    (hs : 4*m ≤ 3*a) (hk : 0 < k) : IntegrableOn (weight w) (Ioi a) := by
  have hi := (majorant_integrable k).mono_set (Ioi_subset_Ioi (hm.trans ha.le))
  refine Integrable.mono' hi ((weight_continuous w hm ha).mono
    Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg w hw hm ha hs (le_of_lt hr))]
  exact weight_bound hw hm ha hs hk (le_of_lt hr)

theorem costIntegral_mem (hw : Reflecting w a) (hm : 0 ≤ m) (ha : m < a)
    (hs : 4*m ≤ 3*a) (hk : 0 < k) :
    costIntegral w a ∈ Icc 0 ((16*k^2 + 3) * (π/2)) := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact weight_nonneg w hw hm ha hs (le_of_lt hr)
  · rw [← majorant_integral]
    refine le_trans (integral_mono_ae (weight_integrable hw hm ha hs hk)
      ((majorant_integrable k).mono_set (Ioi_subset_Ioi (hm.trans ha.le))) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact weight_bound hw hm ha hs hk (le_of_lt hr)
    · apply setIntegral_mono_set (majorant_integrable k)
      · exact Eventually.of_forall fun r => by change 0 ≤ majorant k r; unfold majorant; positivity
      · exact Eventually.of_forall (fun _ hr => Ioi_subset_Ioi (hm.trans ha.le) hr)

theorem costIntegral_bound (hw : Reflecting w a) (hm : 0 ≤ m) (ha : m < a)
    (hs : 4*m ≤ 3*a) (hk : 0 < k) : costIntegral w a ≤ 3 / a := by
  have ha₀ := hm.trans_lt ha
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha₀).const_mul (3:ℝ)
  have he : (∫ r in Ioi a, 3 * r ^ (-2 : ℝ)) = 3/a := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha₀]
    norm_num [rpow_neg ha₀.le, div_eq_mul_inv]
  rw [← he]
  apply integral_mono_ae (weight_integrable hw hm ha hs hk) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ := ha₀.trans hr
  change weight w r ≤ 3 * r ^ (-2:ℝ)
  rw [Real.rpow_neg hr₀.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact weight_top hw hm ha (le_of_lt hr)

theorem density_le_two {ψ : Solution (schwarzschild m) k (Ioi m)}
    (hw : Reflecting w a) (ho : Outgoing ψ) (hm : 0 ≤ m) (ha : m < a)
    (hs : 6*m ≤ a) (hk : 0 < k) : ψ.N a ≤ 2 := by
  have ha₀ := hm.trans_lt ha
  have hs' : 4*m ≤ 3*a := by linarith
  have hp := ho.N_pos hm hk ha
  have he := inverse_density w hw ho hm hk ha hs'
  have hu : m * costIntegral w a ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (costIntegral_bound hw hm ha hs' hk) hm).trans (by
      rw [← mul_div_assoc, div_le_iff₀ ha₀]
      linarith)
  have hi : 1/2 ≤ (ψ.N a)⁻¹ := by
    unfold costIntegral at hu
    linarith [sq_nonneg (k*a)]
  rw [← one_div, le_div_iff₀ hp] at hi
  linarith

end HawkingRadiation.Transfer.Schwarzschild
