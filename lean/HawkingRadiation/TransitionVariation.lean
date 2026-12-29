import HawkingRadiation.TransitionRemainder

/-! # Uniform differentiability in the integral of the two controls -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

theorem variation_limit (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {f : ℕ → Exterior} (he : ∀ n, Localized (f n) a b) (ht : ∀ n, (f n).τ = τ)
    (hm : ∀ n, 0 < size (f n) a b) (hs : Tendsto (fun n => size (f n) a b) atTop (𝓝 0)) :
    Tendsto (fun n => (sphericalPower (f n) - Charged.power τ -
      firstVariation (f n) a b (lapsePrice τ) (stressPrice τ)) / size (f n) a b)
      atTop (𝓝 0) := by
  let A := Charged.exterior τ
  obtain ⟨C,hC,η,hη,h⟩ := uniform_control ha hab hτ
  have hd : ∀ᶠ n in atTop, controlled (f n) τ a b C :=
    (hs.eventually_lt_const hη).mono fun n hn => h _ (he n) (ht n) hn.le
  have hc := hs.const_mul C
  rw [mul_zero] at hc
  have hp (x : ℝ) (hx : 1 < x) :
      Tendsto (fun n => pairing A (f n) x) atTop (𝓝 (pairing A A x)) :=
    pairing_limit A hc hx (hd.mono fun n hn =>
      ⟨(mul_pos hC (hm n)).le,fun y hy => (hn y hy).1⟩)
  have hl (x : ℝ) (hx : 1 < x) :
      Tendsto (fun n => remainder (f n) τ a b x) atTop (𝓝 0) := by
    have hu := ((hp x hx).sub_const (pairing A A x)).abs.const_mul (C/x)
    have hv := (hc.div_const x).mul_const |pairing A A x|
    simp only [sub_self,abs_zero,mul_zero] at hu
    simp only [zero_div,zero_mul] at hv
    have hh := hu.add hv
    rw [add_zero] at hh
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero'
      (.of_forall fun _ => abs_nonneg _) (hd.mono fun n hn => remainder_bound (hm n) hn hx) hh
  have hi : Tendsto (fun n => ∫ x in Ioi 1, remainder (f n) τ a b x) atTop
      (𝓝 (∫ _ : ℝ in Ioi 1, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (hd.mono fun n hn => (remainder_integrable hC (hm n) hn (he n) hτ).aestronglyMeasurable)
      ?_ ((decay_integrable zero_lt_one).const_mul (3*C*envelope A)) ?_
    · filter_upwards [hd,hs.eventually_lt_const zero_lt_one] with n hn hs'
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
        remainder_majorant hC (hm n) hs'.le hn hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hl x hx
  rw [integral_zero] at hi
  exact hi.congr' (hd.mono fun n hn => remainder_eq hC (hm n) hn (he n) (ht n))

/-- The error is little-oh of the total control mass, uniformly over all
admissible shapes on the fixed annulus, including concentrating sequences. -/
theorem first_variation (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    VariationLaw τ a b (lapsePrice τ) (stressPrice τ) := by
  intro δ hδ
  by_contra! h
  choose f he ht hm hsmall hbad using
    fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have hs : Tendsto (fun n => size (f n) a b) atTop (𝓝 0) :=
    squeeze_zero (fun n => (hm n).le) hsmall tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := ((variation_limit ha hab hτ he ht hm hs).abs.eventually_lt_const
    (by simpa using hδ : |(0:ℝ)| < δ)).exists
  rw [abs_div,abs_of_pos (hm n),div_lt_iff₀ (hm n)] at hn
  exact hn.not_ge (hbad n).le

end HawkingRadiation.Response
