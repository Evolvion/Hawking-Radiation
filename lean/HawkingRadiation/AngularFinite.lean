import HawkingRadiation.AngularShell

/-!
# Finiteness of angular power on every exterior

Use unitarity at the very bottom of the spectrum and above the shell
barrier. In between, use the integrated transmission budget. This gives
a summable majorant for the *integrals* even in the presence of remote
barriers. Neither a charged core nor a vacuum tail is assumed.
-/
noncomputable section
namespace HawkingRadiation.Angular
open Set Filter MeasureTheory Real HawkingRadiation.Uniform
open scoped ENNReal

namespace Green

variable {f : ℝ → ℝ} {C t k α β : ℝ} {e : Exterior} {l : ℕ}

lemma Budget.scale (h : Budget f C) (ht : 0 < t) :
    Budget (fun k => f (t*k)) (t⁻¹*C) where
  pos _ hk := h.pos _ (mul_pos ht hk)
  int := by rw [integrableOn_Ioi_comp_mul_left_iff _ _ ht,mul_zero]; exact h.int
  bound := by
    rw [integral_comp_mul_left_Ioi f 0 ht,mul_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h.bound (by positivity)

lemma Budget.mul (h : Budget f C) {x : ℝ} (hx : 0 ≤ x) :
    Budget (fun k => x*f k) (x*C) where
  pos _ hk := mul_nonneg hx (h.pos _ hk)
  int := h.int.const_mul _
  bound := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.bound hx

private def window (x : ℝ) := (Ioc 0 x).indicator (fun _ => (1:ℝ))

private lemma window_budget (ht : 0 < t) : Budget (window t) t where
  pos _ _ := indicator_nonneg (fun _ _ => zero_le_one) _
  int := ((integrable_indicator_iff measurableSet_Ioc).mpr
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).integrableOn
  bound := by
    rw [window,setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self,setIntegral_const,smul_eq_mul,
      mul_one,Real.volume_real_Ioc_of_le ht.le,sub_zero]

private lemma tail_budget :
    Budget (fun k => k^2*weight k) HawkingRadiation.Spectrum.meanSquare :=
  ⟨fun _ hk => mul_nonneg (sq_nonneg _) (weight_pos hk).le,
    weight_moment 2,weight_second.le⟩

private def pref (t : ℝ) := 90/(4*π^4*t^2)

private lemma planck_div (ht : 0 < t) (ht' : t ≤ 1) (hk : 0 < k) :
    weight k/(4*(t*k)^2) ≤ pref t/((t*k)^2+1) := by
  have he := HawkingRadiation.Spectrum.exp_sub_one_pos hk
  have hu := Real.sum_le_exp_of_nonneg hk.le 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  have hh : k*((t*k)^2+1) ≤ 6*(exp k-1) := by
    have hh := pow_le_pow_left₀ (mul_pos ht hk).le (mul_le_of_le_one_left hk.le ht') 2
    linarith only [mul_le_mul_of_nonneg_left hh hk.le,hu,hk,sq_nonneg k]
  unfold weight HawkingRadiation.Spectrum.p pref
  field_simp
  linarith

private def single (e : Exterior) (l : ℕ) (k : ℝ) :=
  D (spectrum e) l (horizonScale e*k)*weight k

private lemma unitary (e : Exterior) (l : ℕ) (hk : 0 < k) :
    single e l k ≤ weight k/(4*(horizonScale e*k)^2) := by
  rw [single,D,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (weight_pos hk).le
      (transmission_range e l (mul_pos (horizonScale_pos e) hk)).2) (by positivity)

private lemma below (e : Exterior) (l : ℕ) (hk : 0 < k) (ht : horizonScale e ≤ 1) :
    single e l k ≤ pref (horizonScale e) := by
  have hp := horizonScale_pos e
  exact (unitary e l hk).trans ((planck_div hp ht hk).trans
    (div_le_self (by unfold pref; positivity) (le_add_of_nonneg_left (sq_nonneg _))))

private lemma middle (hl : 0 < (l:ℝ)) (hβ : 0 < β) (hk : 0 < k)
    (ht : horizonScale e ≤ 1) (hlow : 1/(l:ℝ)^4 ≤ k)
    (hg : β*(eigen l)^4 ≤ transfer e (eigen l) (horizonScale e*k)) :
    single e l k ≤ (4*pref (horizonScale e)/(horizonScale e*β*(l:ℝ)^4)) *
      channel e (eigen l) (horizonScale e*k) := by
  let t := horizonScale e
  let w := t*k
  have hp : 0 < t := horizonScale_pos e
  have hw : 0 < w := mul_pos hp hk
  have hΓ := (transmission_range e l hw).1
  have hx : (l:ℝ)^2 ≤ eigen l := by unfold eigen; nlinarith
  have he : t*β*(l:ℝ)^4 ≤ w * transfer e (eigen l) w := by
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hx 4) hβ.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h₁.trans hg) hw.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlow hp.le) (by positivity))
    field_simp
    exact le_rfl
  have hid : channel e (eigen l) w = w*transfer e (eigen l) w*
      ((spectrum e).Γ l w/(w^2+1))/4 := by
    simp only [channel,cost,spectrum]
    ring
  change (spectrum e).Γ l w/(4*w^2)*weight k ≤ 4*pref t/(t*β*(l:ℝ)^4) * channel e (eigen l) w
  rw [hid,div_mul_eq_mul_div]
  refine le_trans (le_of_eq (show (spectrum e).Γ l w*weight k/(4*w^2) =
    (spectrum e).Γ l w*(weight k/(4*w^2)) by ring)) ?_
  refine (mul_le_mul_of_nonneg_left (planck_div hp ht hk) hΓ.le).trans ?_
  have hp' : 0 < pref t := by unfold pref; positivity
  change (spectrum e).Γ l w * (pref t/(w^2+1)) ≤ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ (spectrum e).Γ l w/(w^2+1))) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ 4*pref t/(t*β*(l:ℝ)^4)))
  field_simp

private lemma above (hl : 0 < (l:ℝ)) (hα : 0 < α) (hk : 0 < k)
    (ht : α*eigen l ≤ (horizonScale e*k)^2) :
    single e l k ≤ horizonScale e^2/(4*α^2*(l:ℝ)^4) * (k^2*weight k) := by
  have hp := horizonScale_pos e
  have hw := weight_pos hk
  have he : (l:ℝ)^2 ≤ eigen l := by unfold eigen; nlinarith
  have hh := pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left he hα.le).trans ht) 2
  refine (unitary e l hk).trans ?_
  field_simp
  linarith


lemma single_budget (e : Exterior) :
    ∃ C : ℝ, ∀ l : ℕ, 1 ≤ l → Budget (single e l) (C/(l:ℝ)^4) := by
  obtain ⟨α,β,hα,hβ,hc⟩ := shell_growth e
  let t := horizonScale e
  have hp : 0 < t := horizonScale_pos e
  have ht : horizonScale e ≤ 1 := by
    rw [horizonScale,div_le_one (by positivity)]
    linarith [e.temperature.2,pi_gt_three]
  have hp' : 0 < pref t := by unfold pref; positivity
  refine ⟨pref t + 4*pref t/(t*β)*(t⁻¹*π) +
    t^2/(4*α^2)*HawkingRadiation.Spectrum.meanSquare,?_⟩
  intro l hl
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have he : 0 ≤ eigen l := by unfold eigen; positivity
  have h₁ := (window_budget (t := 1/(l:ℝ)^4) (by positivity)).mul hp'.le
  have h₂ := ((physical_budget e he).scale hp).mul
    (by positivity : 0 ≤ 4*pref t/(t*β*(l:ℝ)^4))
  have h₃ := tail_budget.mul (by positivity : 0 ≤ t^2/(4*α^2*(l:ℝ)^4))
  have hh := (h₁.add h₂).add h₃
  convert hh.mono (g := single e l) ?_ ?_ using 1
  · ring
  · have hm := (spectrum e).measurable l hl
    have hu : Measurable weight := by unfold weight HawkingRadiation.Spectrum.p; fun_prop
    exact ((hm.comp (show Measurable (fun k => t*k) by fun_prop)).div (by fun_prop)).mul hu
  intro k hk
  have hw := (transmission_range e l (mul_pos hp hk)).1
  have hw' := weight_pos hk
  refine ⟨mul_nonneg (div_nonneg hw.le (by positivity)) hw'.le,?_⟩
  rcases le_total k (1/(l:ℝ)^4) with hk'|hk'
  · refine (below e l hk ht).trans (le_trans ?_
      ((le_add_of_nonneg_right (h₂.pos k hk)).trans (le_add_of_nonneg_right (h₃.pos k hk))))
    rw [window,indicator_of_mem (show k ∈ Ioc 0 (1/(l:ℝ)^4) from ⟨hk,hk'⟩),mul_one]
  rcases le_total ((t*k)^2) (α*eigen l) with ht'|ht'
  · exact (middle hl' hβ hk ht hk' (hc _ _ he ht')).trans
      ((le_add_of_nonneg_left (h₁.pos k hk)).trans (le_add_of_nonneg_right (h₃.pos k hk)))
  · exact (above hl' hα hk ht').trans (le_add_of_nonneg_left ((h₁.add h₂).pos k hk))

end Green

/-- Integrated decay, without geometric restrictions outside the shell. -/
theorem emission_budget (e : Exterior) :
    ∃ C : ℝ, ∀ n : ℕ, Green.Budget (emission e n) (C*majorant n) := by
  obtain ⟨C,hC⟩ := Green.single_budget e
  refine ⟨3*C,?_⟩
  intro n
  have hh := (hC (n+1) (by omega)).mul (by positivity : 0 ≤ 3*(n+1:ℝ))
  have he : 3*(n+1:ℝ)*(C/((n+1:ℕ):ℝ)^4) = 3*C*majorant n := by
    unfold majorant
    push_cast
    field_simp
  rw [he] at hh
  refine hh.mono (emission_measurable _ _) ?_
  intro k hk
  refine ⟨emission_nonneg _ _ hk,?_⟩
  rw [emission,term,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    ((hC (n+1) (by omega)).pos k hk)

theorem emission_summable (e : Exterior) :
    Summable (fun n => ∫ k in Ioi 0, emission e n k) := by
  obtain ⟨C,h⟩ := emission_budget e
  exact Summable.of_nonneg_of_le
    (fun n => setIntegral_nonneg measurableSet_Ioi (fun _ hk => (h n).pos _ hk))
    (fun n => (h n).bound) (summable_majorant.mul_left C)

/-- The extended definition is finite for every exterior. -/
theorem extended_finite (e : Exterior) : extendedPower e ≠ ∞ := by
  obtain ⟨_,h⟩ := emission_budget e
  have hp (n : ℕ) : 0 ≤ᵐ[volume.restrict (Ioi 0)] emission e n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using (h n).pos k hk
  have he (n : ℕ) := (ofReal_integral_eq_lintegral_ofReal (h n).int (hp n)).symm
  rw [extendedPower,extended_series]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg_of_ae (hp n))
    (emission_summable e)]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩

theorem combined_integrable (e : Exterior) : IntegrableOn (combined e) (Ioi 0) :=
  (finite_eq (extended_finite e)).1

theorem extended_eq_power (e : Exterior) : extendedPower e = ENNReal.ofReal (power e) :=
  (finite_eq (extended_finite e)).2

end HawkingRadiation.Angular
