import HawkingRadiation.AngularFinite

/-!
# Feasible temperatures and agreement of the power infima

The Reissner–Nordström exterior realizes every temperature in (0,1].
Thus the real infimum never encounters the empty set on the physical
range, and the extended formulation agrees with it throughout.
-/
noncomputable section
namespace HawkingRadiation.Angular
open Set Filter MeasureTheory Real HawkingRadiation.Uniform
open scoped ENNReal ContDiff Topology

theorem series_ae (e : Exterior) :
    ∀ᵐ k ∂volume.restrict (Ioi 0), Summable (term (spectrum e) (horizonScale e*k)) := by
  have hv : extendedExtra e ≠ ⊤ := fun he => extended_finite e (by simp [extendedPower,he])
  have hm : Measurable (fun k => ∑' n, ENNReal.ofReal (emission e n k)) :=
    Measurable.tsum fun n => (emission_measurable e n).ennreal_ofReal
  filter_upwards [ae_lt_top hm hv,ae_restrict_mem measurableSet_Ioi] with k hk hk'
  have hh := (ENNReal.summable_toReal hk.ne).mul_right (weight k)⁻¹
  simp only [ENNReal.toReal_ofReal (emission_nonneg e _ hk')] at hh
  simpa only [emission,mul_assoc,
    mul_inv_cancel₀ (weight_pos hk').ne',mul_one] using hh

theorem power_series (e : Exterior) : power e = luminosity (exteriorSpectrum e) +
    ∑' n, ∫ k in Ioi 0, emission e n k := by
  obtain ⟨_,h⟩ := emission_budget e
  have hs : Summable (fun n => ∫ k in Ioi 0, ‖emission e n k‖) := by
    refine (emission_summable e).congr fun n => integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact (Real.norm_of_nonneg (emission_nonneg e n hk)).symm
  rw [integral_tsum_of_summable_integral_norm (fun n => (h n).int) hs]
  simp_rw [emission_sum]
  rfl

variable {τ : ℝ}

def chargedExterior (hτ : τ ∈ Ioc (0:ℝ) 1) : Exterior where
  f := Layer.RN τ
  A := fun _ => 1
  E := fun r => (1-τ)/(2*r^2)
  P := fun r => -((1-τ)/(2*r^2))
  S := fun r => (1-τ)/(2*r^2)
  cf := by
    have hr (r : ℝ) (hr : r ∈ Ici (1:ℝ)) := (zero_lt_one.trans_le (mem_Ici.mp hr)).ne'
    unfold Layer.RN
    fun_prop (disch := exact hr _ ‹_›)
  cA := continuousOn_const
  cP := by
    have hr (r : ℝ) (hr : r ∈ Ici (1:ℝ)) := zero_lt_one.trans_le (mem_Ici.mp hr)
    exact (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun r h => (mul_pos (by norm_num) (pow_pos (hr r h) 2)).ne')).neg
  horizon := by simp [Layer.RN]
  regular := rfl
  nondegenerate := by linarith [hτ.1]
  f_pos := by
    intro r hr
    have hr' := zero_lt_one.trans hr
    exact mul_pos (sub_pos.mpr ((div_lt_one hr').mpr hr))
      (sub_pos.mpr ((div_lt_one hr').mpr (by linarith [hτ.1])))
  A_pos := fun _ => zero_lt_one
  normalized := tendsto_const_nhds
  radial := by
    intro r hr
    have := sub_nonneg.mpr hτ.2
    exact (abs_neg _).trans_le (abs_of_nonneg (by positivity)).le
  tangential := by
    intro r hr
    have := sub_nonneg.mpr hτ.2
    exact (abs_of_nonneg (by positivity)).le
  df := by
    intro r hr
    have hr' := zero_lt_one.trans hr
    have hid := hasDerivAt_id' r
    have h₁ := ((hasDerivAt_const _ (1:ℝ)).fun_div hid hr'.ne').const_sub 1
    have h₂ := ((hasDerivAt_const _ (1-τ)).fun_div hid hr'.ne').const_sub 1
    refine (h₁.fun_mul h₂).congr_deriv ?_
    unfold Layer.RN
    field_simp
    ring
  dA := by
    intro r _
    simpa using hasDerivAt_const r (1:ℝ)
  dP := by
    intro r hr
    have hr' := zero_lt_one.trans hr
    have hn : 2*r^2 ≠ 0 := by positivity
    refine ((hasDerivAt_const _ (1-τ)).fun_div
      (((hasDerivAt_id' r).fun_pow 2).const_mul 2) hn).neg.congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,add_neg_cancel,zero_div,zero_mul,sub_zero]
    field_simp
    ring

lemma charged_temperature (hτ : τ ∈ Ioc (0:ℝ) 1) : (chargedExterior hτ).τ = τ := by
  simp only [chargedExterior,Exterior.τ]
  ring

lemma charged_smooth (hτ : τ ∈ Ioc (0:ℝ) 1) : Layer.Smooth (chargedExterior hτ) := by
  have hr (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : r ≠ 0 := (mem_Ioi.mp hr).ne'
  have hE : ContDiffOn ℝ ∞ (fun r : ℝ => (1-τ)/(2*r^2)) (Ioi 0) :=
    contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
      (fun r h => mul_ne_zero (by norm_num) (pow_ne_zero _ (hr r h)))
  refine ⟨?_,contDiffOn_const,hE,hE.neg,hE⟩
  exact (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id hr)).mul
    (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id hr))

theorem feasible (P : Exterior → ℝ) (hτ : τ ∈ Ioc (0:ℝ) 1) : (powers P τ).Nonempty :=
  ⟨_,chargedExterior hτ,charged_smooth hτ,charged_temperature hτ,rfl⟩

theorem nonnegative (e : Exterior) : 0 ≤ power e :=
  (sphere_nonneg e).trans (power_ge e)

theorem power_infimum (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (⨅ e : Exterior, ⨅ _ : Layer.Smooth e, ⨅ _ : e.τ = τ, extendedPower e) =
      ENNReal.ofReal (leastPower power τ) := by
  let z := ⨅ e : Exterior, ⨅ _ : Layer.Smooth e, ⨅ _ : e.τ = τ, extendedPower e
  have hu (e : Exterior) (he : Layer.Smooth e) (ht : e.τ = τ) : z ≤ extendedPower e :=
    iInf_le_of_le e (iInf_le_of_le he (iInf_le _ ht))
  have hz : z ≠ ⊤ := ne_top_of_le_ne_top (extended_finite _)
    (hu _ (charged_smooth hτ) (charged_temperature hτ))
  have hb : ∀ p ∈ powers power τ, z.toReal ≤ p := by
    rintro _ ⟨e,he,ht,rfl⟩
    have hh := hu e he ht
    rw [extended_eq_power] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (nonnegative e))
  have hf := feasible power hτ
  apply le_antisymm
  · exact (ENNReal.ofReal_toReal hz).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_csInf hf hb))
  refine le_iInf fun e => le_iInf fun he => le_iInf fun ht => ?_
  rw [extended_eq_power]
  exact ENNReal.ofReal_le_ofReal (csInf_le ⟨z.toReal,fun _ => hb _⟩ ⟨e,he,ht,rfl⟩)

end HawkingRadiation.Angular
