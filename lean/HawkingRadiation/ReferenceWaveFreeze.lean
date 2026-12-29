import HawkingRadiation.ReferenceWaveRate

/-! # The bounded finite part with all coefficients fixed -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace ReferenceWave

/-- A coefficient can be frozen in front of log(1/τ). -/
structure Frozen (f : ℝ → ℝ) (x : ℝ) : Prop where
  tends : Tendsto f (𝓝[>] 0) (𝓝 x)
  rate : Tendsto (fun τ => (f τ-x)*log (1/τ)) (𝓝[>] (0:ℝ)) (𝓝 0)

namespace Frozen
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem of_gap (ht : Tendsto f (𝓝[>] 0) (𝓝 x)) (C : ℝ)
    (h : ∀ τ θ s, Accurate τ s → Accurate θ s → |f τ -f θ| ≤ C*s) : Frozen f x := by
  refine ⟨ht,?_⟩
  have hh := log_den.inv_tendsto_atTop.const_mul C
  rw [mul_zero] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [accurate,log_den.eventually (eventually_gt_atTop 0)] with τ hτ hp
  have hu : |f τ-x| ≤ C*tol τ :=
    le_of_tendsto (ht.const_sub (f τ)).abs (hτ.2.mono fun θ hθ => h τ θ _ hτ.1 hθ)
  rw [Function.comp_apply,abs_mul,abs_of_pos hp,Pi.inv_apply]
  exact (mul_le_mul_of_nonneg_right hu hp.le).trans_eq (by unfold tol; field_simp)

theorem const (x : ℝ) : Frozen (fun _ => x) x :=
  ⟨tendsto_const_nhds,by simp⟩

theorem add (h : Frozen f x) (g' : Frozen g y) : Frozen (fun τ => f τ+g τ) (x+y) := by
  have hh := h.rate.add g'.rate
  rw [zero_add] at hh
  exact ⟨h.tends.add g'.tends,hh.congr' (.of_forall fun _ => by ring)⟩

theorem sub (h : Frozen f x) (g' : Frozen g y) : Frozen (fun τ => f τ-g τ) (x-y) := by
  have hh := h.rate.sub g'.rate
  rw [zero_sub,neg_zero] at hh
  exact ⟨h.tends.sub g'.tends,hh.congr' (.of_forall fun _ => by ring)⟩

theorem mul (h : Frozen f x) (g' : Frozen g y) : Frozen (fun τ => f τ*g τ) (x*y) := by
  have hh := (h.rate.mul g'.tends).add (g'.rate.const_mul x)
  rw [zero_mul,mul_zero,zero_add] at hh
  exact ⟨h.tends.mul g'.tends,hh.congr' (.of_forall fun _ => by ring)⟩

theorem sq (h : Frozen f x) : Frozen (fun τ => f τ^2) (x^2) := by
  simp_rw [pow_two]
  exact h.mul h

theorem div (h : Frozen f x) (g' : Frozen g y) (hy : y ≠ 0) :
    Frozen (fun τ => f τ/g τ) (x/y) := by
  have hh := ((h.rate.mul_const y).sub (g'.rate.const_mul x)).div (g'.tends.mul_const y)
    (mul_ne_zero hy hy)
  rw [zero_mul,mul_zero,sub_zero,zero_div] at hh
  refine ⟨h.tends.div g'.tends hy,hh.congr' ?_⟩
  filter_upwards [g'.tends.eventually_ne hy] with τ hτ
  simp only [Pi.div_apply]
  field_simp
  ring

end Frozen

theorem frozen_lapse : Frozen lapse AStar :=
  Frozen.of_gap reference_limits.1 6 (fun _ _ _ h g => h.lapse_gap g)

theorem frozen_mass : Frozen mass muStar :=
  Frozen.of_gap reference_limits.2 624 (fun _ _ _ h g => h.mass_gap g)

theorem frozen_lead :
    Frozen (fun τ => lead (reference τ).g 2) (Offset.total lStar 0) :=
  Frozen.of_gap lead_limit (104/(AStar/50)^2) (fun _ _ _ h g => h.lead_gap g le_rfl)

variable {δ : ℝ → ℝ}
  (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Profile (reference τ) (scale τ) (AStar/2) (δ τ) (mass τ))

include h

theorem charge_limit : Tendsto δ (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := ht.div frozen_lapse.tends AStar_pos.ne'
  rw [zero_div] at hh
  refine tendsto_nhdsWithin_iff.mpr ⟨hh.congr' ?_,h.mono fun _ hx => hx.charge.1⟩
  filter_upwards [h,reference_temperature] with τ hx he
  exact (div_eq_iff ((reference τ).A_pos le_rfl).ne').mpr (he.symm.trans hx.temperature)

theorem frozen_log : Frozen (fun τ => log (1+δ τ) / δ τ) 1 := by
  have hl := ((hasDerivAt_log one_ne_zero).tendsto_slope_zero_right.comp (charge_limit h))
  rw [inv_one] at hl
  refine ⟨hl.congr' (.of_forall fun τ => ?_),?_⟩
  · simp only [Function.comp_apply,smul_eq_mul,log_one,sub_zero,div_eq_mul_inv,mul_comm]
  have hh := (log_power 1).div frozen_lapse.tends AStar_pos.ne'
  rw [zero_div] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [h,reference_temperature,log_den.eventually (eventually_gt_atTop 0)]
    with τ hp he hv
  have hd := hp.charge.1
  have hh' : |log (1+δ τ)/δ τ-1| ≤ δ τ := by
    have hu := one_sub_inv_le_log_of_pos (show 0 < 1+δ τ by positivity)
    rw [← one_div,sub_le_comm,le_div_iff₀ (by positivity)] at hu
    have hb := log_le_sub_one_of_pos (show 0 < 1+δ τ by positivity)
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor <;> nlinarith only [hu,hb,sq_nonneg (δ τ),mul_le_mul_of_nonneg_left hb hd.le]
  have he' : τ/lapse τ = δ τ :=
    (div_eq_iff ((reference τ).A_pos le_rfl).ne').mpr (he.symm.trans hp.temperature)
  rw [Function.comp_apply,abs_mul,abs_of_pos hv,Pi.div_apply,pow_one,← div_mul_eq_mul_div,he']
  exact mul_le_mul_of_nonneg_right hh' hv.le

theorem frozen_shift :
    Frozen (fun τ => shift (reference τ) (scale τ) (δ τ)) bStar := by
  have hh := frozen_lead.sub ((frozen_log h).div frozen_lapse AStar_pos.ne')
  refine ⟨shift_limit h,hh.rate.congr' ?_⟩
  filter_upwards [h] with τ hp
  have ht := hp.time
  have hd := hp.charge.1
  have ha := (reference τ).A_pos (r := 1) le_rfl
  rw [shift,start,lapse,bStar]
  congr 3
  field_simp
  linear_combination -log (1+δ τ)*hp.charge_eq

theorem frozen_kappa :
    Frozen (fun τ => Finite.kappa (mass τ) (lapse τ)
      (shift (reference τ) (scale τ) (δ τ)) 0) (kappaStar bStar) := by
  have hp := AStar_pos
  exact (Frozen.const (5/21)).mul
    (((((Frozen.const 11).mul frozen_mass.sq).div (Frozen.const 6) (by norm_num)).sub
      (Frozen.const (4*0/3))).add (((Frozen.const 6).div frozen_lapse.sq (by positivity)).add
        (((Frozen.const 4).div frozen_lapse hp.ne').mul (frozen_shift h))))

theorem freeze_cost :
    Tendsto (fun τ =>
      (Spectrum.powerSlope (mass τ) (lapse τ)-sigmaStar)/τ +
      Finite.kappa (mass τ) (lapse τ) (shift (reference τ) (scale τ) (δ τ)) 0 *
        (log (1/τ)+log (4*π)) - kappaStar bStar*log (1/τ))
      (𝓝[>] (0:ℝ)) (𝓝 (-(Support.seriesMoment*muStar/(2*AStar))/(4*π)
        + kappaStar bStar*log (4*π))) := by
  have hh := (cost_rate.add ((frozen_kappa h).tends.mul_const (log (4*π)))).add
    (frozen_kappa h).rate
  rw [add_zero] at hh
  exact hh.congr' (.of_forall fun _ => by ring)

end ReferenceWave

open ReferenceWave

theorem reference_spherical_finite_bound :
    ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] (0:ℝ), |quadraticPart
      (fun z => luminosity (exteriorSpectrum (reference z))) sigmaStar (kappaStar bStar) τ| ≤ C := by
  obtain ⟨δ,hd⟩ := profile
  let c := -(Support.seriesMoment*muStar/(2*AStar))/(4*π) + kappaStar bStar*log (4*π)
  refine ⟨logError (AStar/2)/(4*π)^2+(|c|+1),?_⟩
  filter_upwards [numerator_bound hd,(freeze_cost hd).abs.eventually_lt_const
    (show |c| < |c|+1 by linarith),self_mem_nhdsWithin] with τ hu hv hτ
  have hp : 0 < τ := hτ
  rw [quadraticPart]
  refine le_trans ?_ ((abs_add_le ..).trans (add_le_add hu hv.le))
  exact le_of_eq (congrArg abs (by field_simp; ring))

end HawkingRadiation
