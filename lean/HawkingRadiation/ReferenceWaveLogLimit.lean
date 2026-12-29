import HawkingRadiation.ReferenceWaveShiftLimit

/-! # The second logarithm on the prescribed-temperature reference

All geometric and scattering quantities in the limit are obtained from
the smooth exteriors. The coefficient uses log(1/τ), in the convention
of the finite expansion.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace ReferenceWave

def scale (τ : ℝ) := horizonScale (reference τ)
def mass (τ : ℝ) := (reference τ).Mg 6
def lapse (τ : ℝ) := (reference τ).A 1

theorem profile : ∃ δ : ℝ → ℝ, ∀ᶠ τ in 𝓝[>] (0:ℝ),
    Profile (reference τ) (scale τ) (AStar/2) (δ τ) (mass τ) := by
  classical
  let P (τ d : ℝ) := Profile (reference τ) (scale τ) (AStar/2) d (mass τ)
  refine ⟨fun τ => if h : ∃ d, P τ d then Classical.choose h else 0,?_⟩
  filter_upwards [reference_eventually] with τ ht
  have hh : ∃ d, P τ d := ht.2
  rw [dite_eq_left hh]
  exact Classical.choose_spec hh

theorem cost_rate :
    Tendsto (fun τ => (Spectrum.powerSlope (mass τ) (lapse τ)-sigmaStar)/τ)
      (𝓝[>] (0:ℝ)) (𝓝 (-(Support.seriesMoment*muStar/(2*AStar))/(4*π))) := by
  obtain ⟨K,_,hk⟩ := reference_rates (le_refl 6)
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ht.const_mul K
  rw [mul_zero] at hh
  have hz : Tendsto (fun τ => (lapse τ-AStar)/τ) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [hk,Angular.reference_matching,self_mem_nhdsWithin] with τ hu hv hw
    obtain ⟨_,_,h⟩ := hv
    have hp : 0 < τ := hw
    rw [Function.comp_apply,lapse,← (h.core (101/100) (by norm_num)).2,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hu.1]
  have hm : Tendsto (fun τ => (mass τ-muStar*(1-τ/(2*AStar)))/τ)
      (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [hk,self_mem_nhdsWithin] with τ hu hw
    have hp : 0 < τ := hw
    rw [Function.comp_apply,mass,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [hu.2]
  have ha : Tendsto lapse (𝓝[>] (0:ℝ)) (𝓝 AStar) := reference_limits.1
  have h₀ := AStar_pos
  have he := (((hm.const_mul Support.seriesMoment).sub
    ((hz.div (ha.mul_const AStar) (by positivity)).const_mul
      (12*π-2*Support.seriesMoment))).sub_const
        (Support.seriesMoment*muStar/(2*AStar))).div_const (4*π)
  rw [mul_zero,zero_div,mul_zero,sub_zero,zero_sub] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hp : 0 < τ := hτ
  have hl : 0 < lapse τ := (reference τ).A_pos le_rfl
  simp only [Pi.div_apply,sigmaStar,slope_eq_cost,cost]
  field_simp
  ring

theorem kappa_limit {δ : ℝ → ℝ} (h : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    Profile (reference τ) (scale τ) (AStar/2) (δ τ) (mass τ)) :
    Tendsto (fun τ => Finite.kappa (mass τ) (lapse τ)
        (shift (reference τ) (scale τ) (δ τ)) 0) (𝓝[>] (0:ℝ)) (𝓝 (kappaStar bStar)) := by
  have ha : Tendsto lapse (𝓝[>] (0:ℝ)) (𝓝 AStar) := reference_limits.1
  have hm : Tendsto mass (𝓝[>] (0:ℝ)) (𝓝 muStar) := reference_limits.2
  have hb : Tendsto (fun τ => shift (reference τ) (scale τ) (δ τ))
      (𝓝[>] (0:ℝ)) (𝓝 bStar) := shift_limit h
  have hp := AStar_pos
  unfold kappaStar Finite.kappa Finite.bPlus Finite.bMinus Finite.cMinus
  exact (((((hm.pow 2).const_mul 11).div_const 6).sub_const (4*0/3)).add
    ((tendsto_const_nhds.div (ha.pow 2) (by positivity)).add
      ((tendsto_const_nhds.div ha hp.ne').mul hb))).const_mul (5/21)

theorem log_den : Tendsto (fun τ : ℝ => log (1/τ)) (𝓝[>] 0) atTop := by
  simp only [one_div,log_inv]
  exact tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero

theorem numerator_bound {δ : ℝ → ℝ} (h : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    Profile (reference τ) (scale τ) (AStar/2) (δ τ) (mass τ)) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ),
    |(luminosity (exteriorSpectrum (reference τ))-1-
       Spectrum.powerSlope (mass τ) (lapse τ)*τ)/τ^2 -
      Finite.kappa (mass τ) (lapse τ) (shift (reference τ) (scale τ) (δ τ)) 0 *
        (log (1/τ)+log (4*π))| ≤ logError (AStar/2)/(4*π)^2 := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto scale (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx := ht.div_const (4*π)
    rw [zero_div] at hx
    apply hx.congr'
    filter_upwards [reference_temperature] with τ hu
    rw [scale,horizonScale,hu]
  filter_upwards [h,reference_temperature,hh.eventually_lt_const (half_pos AStar_pos),
    hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/12),self_mem_nhdsWithin]
    with τ hp hu ha hb hτ
  have hx : 0 < τ := hτ
  have he := logarithm hp ha.le (by linarith) (exteriorSpectrum_physical (reference τ))
  have hs : scale τ = τ/(4*π) := by rw [scale,horizonScale,hu]
  have hl : log (1/scale τ) = log (1/τ)+log (4*π) := by
    rw [hs,div_div_eq_mul_div,← div_mul_eq_mul_div,
      log_mul (by positivity) (by positivity)]
  rw [hu,hl,hs] at he
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hx),← abs_of_pos (sq_pos_of_pos hx),
    ← abs_mul,abs_of_pos (sq_pos_of_pos hx),sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos hx).ne']
  unfold lapse
  rw [hs]
  exact le_trans (le_of_eq (congrArg abs (by ring))) (he.trans_eq (by ring))

end ReferenceWave

open ReferenceWave

theorem reference_spherical_log :
    Tendsto (fun τ => (luminosity (exteriorSpectrum (reference τ)) - 1 - sigmaStar*τ) /
      (τ^2 * log (1/τ))) (𝓝[>] (0:ℝ)) (𝓝 (kappaStar bStar)) := by
  obtain ⟨δ,hd⟩ := profile
  let f (τ : ℝ) :=
    (luminosity (exteriorSpectrum (reference τ))-1-
       Spectrum.powerSlope (ReferenceWave.mass τ) (lapse τ)*τ)/τ^2 -
      Finite.kappa (ReferenceWave.mass τ) (lapse τ) (shift (reference τ) (scale τ) (δ τ)) 0 *
        (log (1/τ)+log (4*π))
  have hz : Tendsto (fun τ => f τ/log (1/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (tendsto_const_nhds.squeeze'
      ((tendsto_const_nhds (x := logError (AStar/2)/(4*π)^2)).div_atTop log_den)
      (.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [numerator_bound hd,log_den.eventually (eventually_gt_atTop 0)] with τ hu hv
    rw [Function.comp_apply,abs_div,abs_of_pos hv]
    exact div_le_div_of_nonneg_right hu hv.le
  have hl := ((tendsto_const_nhds (x := log (4*π))).div_atTop log_den).const_add 1
  have hh := ((hz.add (cost_rate.div_atTop log_den)).add ((kappa_limit hd).mul hl))
  rw [zero_add,add_zero,mul_one,zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin,log_den.eventually (eventually_gt_atTop 0)] with τ hτ hu
  have hp : 0 < τ := hτ
  unfold f
  field_simp
  ring

end HawkingRadiation
