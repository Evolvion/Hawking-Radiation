import HawkingRadiation.TransitionControlBounds

/-! # The speed response and its nonlinear error

All constants depend only on the annulus and the prescribed temperature.
The size of the perturbation uses the integral of the two nonnegative
controls, allowing narrow, high layers.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response
namespace Localized

variable {a b s r τ : ℝ} {e : Exterior} (he : Localized e a b)
include he

theorem radial_integrable : IntegrableOn (radial e) (Icc a b) :=
  (he.cr.mono (fun _ h => he.start.le.trans h.1)).integrableOn_Icc

theorem tangential_integrable : IntegrableOn (tangential e) (Icc a b) :=
  (he.ct.mono (fun _ h => he.start.le.trans h.1)).integrableOn_Icc

theorem control_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (r : ℝ) :
    IntegrableOn (fun s => hu r s (f s) * radial e s + hv r s * tangential e s) (Icc a b) := by
  have hs : Icc a b ⊆ Ici (1:ℝ) := fun _ h => he.start.le.trans h.1
  have hp (s : ℝ) (h : s ∈ Icc a b) : s ≠ 0 :=
    (zero_lt_one.trans (he.start.trans_le h.1)).ne'
  let u₀ (s : ℝ) := -(1-1/r)^2
  let u₁ (s : ℝ) := (-(s-1)^2/s - s*f s + (1-s^2+5*s^2*f s)*(1/s-1/r))/r
  have hc : ContinuousOn u₁ (Icc a b) := by unfold u₁; fun_prop (disch := exact hp)
  have hc₀ : IntegrableOn u₀ (Icc a b) (volume : Measure ℝ) := continuousOn_const.integrableOn_Icc
  have hc₁ := hc.integrableOn_Icc (μ := volume)
  have hu' : IntegrableOn (fun s => hu r s (f s)) (Icc a b) := by
    refine ((hc₀.indicator (measurableSet_Ioi (a := r))).add
      (hc₁.indicator (measurableSet_Iic (a := r)))).congr_fun ?_ measurableSet_Icc
    intro s _
    rcases lt_or_ge r s with h|h
    · simp [hu,h,h.not_ge,u₀]
    · simp [hu,h,h.not_gt,u₁]
  have hv' : ContinuousOn (fun s => hv r s) (Icc a b) := by unfold hv; fun_prop
  exact (hu'.mul_continuousOn (he.cr.mono hs) isCompact_Icc).add
    (hv'.mul (he.ct.mono hs)).integrableOn_Icc

theorem size_nonneg : 0 ≤ size e a b := by
  apply setIntegral_nonneg measurableSet_Icc
  intro s hs
  have hp := he.start.trans_le hs.1
  exact add_nonneg (radial_nonneg _ hp) (tangential_nonneg _ hp)

theorem lapse_bound (hr : 1 ≤ r) : 1-e.A r ≤ size e a b := by
  refine (sub_le_sub_left (e.lapse_mono (mem_Ici.mpr le_rfl) hr hr) 1).trans ?_
  rw [he.horizon_lapse,size,integral_add he.radial_integrable he.tangential_integrable]
  exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Icc
    (fun s hs => tangential_nonneg _ (he.start.trans_le hs.1)))

theorem metric_gap (hr : 1 < r) : |e.f r - e.g r| ≤ size e a b := by
  rw [abs_of_nonneg (sub_nonneg.mpr (e.speed_bounds hr).2.1),Exterior.g,← one_sub_mul]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (e.lapse_le_one hr.le))
    (e.f_lt_one hr.le).le).trans (he.lapse_bound hr.le)

private theorem controlled {u : ℝ → ℝ} {M : ℝ}
    (hu : ∀ s ∈ Icc a b, |u s| ≤ M * (radial e s + tangential e s)) :
    |∫ s in Icc a b, u s| ≤ M * size e a b := by
  unfold size
  rw [← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((he.radial_integrable.add he.tangential_integrable).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs]
  exact hu s hs

theorem speed_bound (ht : e.τ = τ) (hr : 1 < r) :
    |e.g r - Layer.RN τ r| ≤ controlConstant a b τ * (Layer.RN τ r)^2 / r * size e a b := by
  have hτ : τ ∈ Ioc (0:ℝ) 1 := ht ▸ e.temperature
  rw [← ht, he.speed_identity hr,ht]
  unfold speedChange
  apply he.controlled
  intro s hs
  have hp := he.start.trans_le hs.1
  have h₁ := radial_nonneg e hp
  have h₂ := tangential_nonneg e hp
  have hc := control_dominated he.start he.order hτ hs hr ⟨e.f_nonneg hp.le,(e.f_lt_one hp.le).le⟩
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂,mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (abs_nonneg _)).trans hc) h₁)
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans hc) h₂)

theorem relative_speed_bound (ht : e.τ = τ) (hr : 1 < r) :
    |e.g r - Layer.RN τ r| ≤ Layer.RN τ r * (controlConstant a b τ * size e a b) := by
  have hτ : τ ∈ Ioc (0:ℝ) 1 := ht ▸ e.temperature
  have hf := rn_speed_bounds hτ hr
  have hc := controlConstant_pos he.start he.order hτ
  have h₁ := div_le_self (mul_nonneg hc.le (sq_nonneg (Layer.RN τ r))) hr.le
  have h₂ : (Layer.RN τ r)^2 ≤ Layer.RN τ r := by nlinarith [hf.1,hf.2.1]
  refine (he.speed_bound ht hr).trans ?_
  rw [← mul_assoc,mul_comm (Layer.RN τ r)]
  exact mul_le_mul_of_nonneg_right
    (h₁.trans (mul_le_mul_of_nonneg_left h₂ hc.le)) he.size_nonneg

theorem metric_bound (ht : e.τ = τ) (hr : 1 < r) :
    |e.f r - Layer.RN τ r| ≤ (1+controlConstant a b τ)*size e a b := by
  have hτ : τ ∈ Ioc (0:ℝ) 1 := ht ▸ e.temperature
  have hf := rn_speed_bounds hτ hr
  have hc := controlConstant_pos he.start he.order hτ
  have h₁ := (he.relative_speed_bound ht hr).trans
    (mul_le_of_le_one_left (mul_nonneg hc.le he.size_nonneg) hf.2.1)
  rw [add_mul,one_mul,← sub_add_sub_cancel (e.f r) (e.g r) (Layer.RN τ r)]
  exact (abs_add_le ..).trans (add_le_add (he.metric_gap hr) h₁)

theorem speed_remainder (ht : e.τ = τ) (hr : 1 < r) :
    |e.g r - Layer.RN τ r - speedChange e (Layer.RN τ) a b r| ≤
      controlConstant a b τ * (Layer.RN τ r)^2 / r *
       ((1+controlConstant a b τ)*size e a b) * size e a b := by
  have hτ : τ ∈ Ioc (0:ℝ) 1 := ht ▸ e.temperature
  have hs : Icc a b ⊆ Ici (1:ℝ) := fun _ h => he.start.le.trans h.1
  have hp (s : ℝ) (h : s ∈ Icc a b) : s ≠ 0 :=
    (zero_lt_one.trans (he.start.trans_le h.1)).ne'
  have hc := controlConstant_pos he.start he.order hτ
  have hq := zero_lt_one.trans hr
  have hf : ContinuousOn (Layer.RN τ) (Icc a b) := by
    unfold Layer.RN
    fun_prop (disch := exact hp)
  rw [← ht, he.speed_identity hr, ht]
  unfold speedChange
  rw [← integral_sub (he.control_integrable (e.cf.mono hs) r) (he.control_integrable hf r)]
  apply he.controlled
  intro s h
  have hl := he.start.trans_le h.1
  have h₁ := radial_nonneg e hl
  have h₂ := tangential_nonneg e hl
  have h₃ := he.size_nonneg
  have hu := control_lipschitz he.start he.order hτ h hr (e.f s) (Layer.RN τ s)
  rw [add_sub_add_right_eq_sub,← sub_mul,abs_mul,abs_of_nonneg h₁]
  exact mul_le_mul
    (hu.trans (mul_le_mul_of_nonneg_left (he.metric_bound ht hl) (by positivity)))
    (le_add_of_nonneg_right h₂) h₁ (by positivity)

end Localized
end HawkingRadiation.Response
