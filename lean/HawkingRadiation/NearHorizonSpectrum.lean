import HawkingRadiation.NearHorizonOptical

/-! # Convergence of the transmission at each positive frequency -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.NearHorizon

open Transfer HawkingRadiation.Uniform Response

variable {k x : ℝ} {n : ℕ}

def residual (n : ℕ) (k x : ℝ) :=
  optical n x * rightModes.atCut (modes (family n)) k x

theorem residual_continuous (n : ℕ) (hk : 0 < k) :
    ContinuousOn (residual n k) (Ioi wall) := by
  have hh := (modes (family n)).speed
  have hc : ContinuousOn (optical n) (Ioi wall) := by
    intro x hx
    have hu := wall_gt.trans hx
    exact ((continuousAt_const.div (hh.diff hu).continuousAt (hh.pos hu).ne').sub
      (continuousAt_const.div (outer_speed.diff hu).continuousAt
        (outer_speed.pos hu).ne')).continuousWithinAt
  exact hc.mul ((response_continuous (rightModes.out hk)
    ((modes (family n)).inc hk) t_pos hk).mono (Ioi_subset_Ioi wall_gt.le))

theorem residual_bound (hm : |outsideMass n-μ| ≤ 5) (hk : 0 < k) (hx : wall < x) :
    ‖residual n k x‖ ≤ bound * budget t k * decay x := by
  rw [Real.norm_eq_abs]
  exact response_majorant outer_speed (rightModes.out hk) ((modes (family n)).inc hk)
    t_pos hk (wall_gt.trans hx) bound_pos.le (optical_bound hm hx)

theorem residual_tendsto (hk : 0 < k) (hx : wall < x) :
    Tendsto (fun n => residual n k x) atTop (𝓝 0) := by
  have hu := (optical_tendsto hx).abs.mul_const (budget t k / √x)
  rw [abs_zero,zero_mul] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hu
  simp only [Function.comp_apply,residual,abs_mul]
  exact mul_le_mul_of_nonneg_left (rightModes.atCut_bound (modes (family n))
    hk (wall_gt.trans hx)) (abs_nonneg _)

theorem difference (hm : |outsideMass n-μ| ≤ 5) (hk : 0 < k) :
    exteriorSpectrum (family n) k - sharpSpectrum k =
      ∫ x in Ioi wall, residual n k x := by
  have ho := rightModes.out hk
  have hi := (modes (family n)).inc hk
  have hh := (modes (family n)).speed
  have hc := (value_deriv ho hi t_pos hk wall_gt).continuousAt.continuousWithinAt
    (s:=Ici wall)
  have he := at_infinity ho ((modes (family n)).out hk) hi outer_speed hh t_pos hk wall_gt
  have hint : IntegrableOn (residual n k) (Ioi wall) := by
    refine Integrable.mono' ((decay_integrable wall_pos).const_mul (bound*budget t k))
      ((residual_continuous n hk).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using residual_bound hm hk hx
  have hd : ∀ x ∈ Ioi wall, HasDerivAt
      (value (rightModes.outer k) ((modes (family n)).inner k)) (residual n k x) x :=
    fun _ hx => value_deriv ho hi t_pos hk (wall_gt.trans hx)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint he,
    spectrum_eq (family_temp n) hk]
  exact congrArg (fun z => ((modes (family n)).outer k).D
    ((modes (family n)).inner k) wall-z) (match_core (width_pos n) hk).symm

theorem spectrum_tendsto (hk : 0 < k) :
    Tendsto (fun n => exteriorSpectrum (family n) k) atTop (𝓝 (sharpSpectrum k)) := by
  have hm : ∀ᶠ n in atTop, |outsideMass n-μ| ≤ 5 := by
    have hd := (mass_tendsto.sub_const μ).abs
    rw [sub_self,abs_zero] at hd
    exact hd.eventually_le_const (by norm_num)
  have hu := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi wall)) (F:=fun n => residual n k) (f:=fun _ => 0)
    (fun x => bound * budget t k * decay x)
    (.of_forall fun n => (residual_continuous n hk).aestronglyMeasurable measurableSet_Ioi)
    (hm.mono fun n hn => (ae_restrict_mem measurableSet_Ioi).mono fun _ hx =>
      residual_bound hn hk hx)
    ((decay_integrable wall_pos).const_mul (bound*budget t k))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => residual_tendsto hk hx)
  have hd := hu.add_const (sharpSpectrum k)
  rw [integral_zero,zero_add] at hd
  refine hd.congr' ?_
  filter_upwards [hm] with n hn
  rw [← difference hn hk,sub_add_cancel]

end HawkingRadiation.NearHorizon
