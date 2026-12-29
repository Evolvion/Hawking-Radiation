import HawkingRadiation.HotPhysicalLimit

/-! The hot bound for the physical exterior and its spherical waves.
No family of truncated propagators or spectral convergence is an input. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {g : ℝ → ℝ} {a b t : ℝ}

/-- The coefficient is the ratio determined by physical outgoing and
incoming waves. The wall location is immaterial and can depend on k. -/
def PhysicalSpectrum (g : ℝ → ℝ) (t : ℝ) (D : ℝ → ℝ) : Prop :=
  ∀ k > 0, ∃ P Q : Solution g k (Ioi t), Outgoing P ∧ Incoming Q ∧
    ∃ R > t, D k = P.D Q R

/-- Recover the transmission from the scalar spectrum. -/
def unscale (t : ℝ) (D : ℝ → ℝ) (k : ℝ) := 4*t^2*k^2*D k

theorem finite_truncation (hg : Speed g t) (ha : t < a) (hab : a ≤ b)
    (hu : ∀ r > t, g r ≤ 1-t/r) :
    ∃ p : FiniteLead t, p.B = a ∧ p.X = b ∧ p.g = g := by
  let v (r : ℝ) := 1/g r
  have hc : ContinuousOn v (Icc a b) := fun r hr =>
    (continuousAt_const.div (hg.diff (ha.trans_le hr.1)).continuousAt
      (hg.pos (ha.trans_le hr.1)).ne').continuousWithinAt
  have hv (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ v r :=
    one_div_nonneg.mpr (hg.pos (ha.trans hr.1)).le
  choose wave hw using finite_wave (hg.radius_pos ha) hab v hc hv
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨{ B := a, X := b, g := g, left := ha.le
            speed := fun r hr => ⟨hg.pos (ha.trans hr.1),hu r (ha.trans hr.1)⟩
            wave := wave, optical := hw
            finite := ⟨V,(norm_nonneg _).trans (hV a (left_mem_Icc.mpr hab)),?_⟩ },rfl,rfl,rfl⟩
  intro r hr
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hV r (Ioo_subset_Icc_self hr))

theorem thermal_envelope (e : Exterior) (ht : 0 < t) (r : ℝ) (hr : t < r) :
    thermal e t r ≤ 1-t/r := by
  have h := e.speed_bounds ((one_lt_div ht).mpr hr)
  have he := h.2.1.trans h.2.2
  rwa [one_div, inv_div] at he

namespace PhysicalSpectrum
variable {D : ℝ → ℝ} (h : PhysicalSpectrum g t D)
include h

theorem transmission_bounds (ht : 0 < t) (k : ℝ) (hk : 0 < k) :
    unscale t D k ∈ Ioc 0 1 := by
  obtain ⟨P,Q,ho,hi,R,hR,he⟩ := h k hk
  unfold unscale
  rw [he,Solution.D,mul_div_cancel₀ _ (by positivity)]
  exact ho.transmission_bounds hi ht hk hR

theorem exhaust (hg : Speed g t) (ht : 0 < t) (hu : ∀ r > t, g r ≤ 1-t/r) :
    ∃ p : ℕ → FiniteLead t, ∀ k > 0, Tendsto (fun n => (p n).transmission k)
      atTop (𝓝 (unscale t D k)) := by
  let a (n : ℕ) := t+1/(n+1:ℝ)
  let b (n : ℕ) := t+(n+1:ℝ)
  have ha (n : ℕ) : t < a n := lt_add_of_pos_right _ (by positivity)
  have hb (n : ℕ) : a n ≤ b n := by
    refine add_le_add_right ((div_le_one (by positivity : 0 < (n+1:ℝ))).mpr ?_ |>.trans ?_) t
    · simp
    · simp
  have ha' : Tendsto a atTop (𝓝 t) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  choose p hp using fun n => finite_truncation hg (ha n) (hb n) hu
  refine ⟨p,?_⟩
  intro k hk
  obtain ⟨P,Q,ho,hi,R,hR,he⟩ := h k hk
  have h₁ : (fun n => (p n).B) = a := funext fun n => (hp n).1
  have h₂ : (fun n => (p n).X) = b := funext fun n => (hp n).2.1
  unfold unscale
  rw [he,Solution.D,mul_div_cancel₀ _ (by positivity)]
  exact transmission_limit ho hi hg ht hk hR (a := fun n => (p n).B)
    (b := fun n => (p n).X) (fun n => (hp n).1.symm ▸ ha n)
    (h₁.symm ▸ ha') (h₂.symm ▸ hb') (fun n => (p n).wave k)
    (fun n => by rw [(p n).optical,(hp n).2.2])

theorem measurable (hg : Speed g t) (ht : 0 < t) (hu : ∀ r > t, g r ≤ 1-t/r) :
    Measurable ((Ioi (0:ℝ)).indicator D) := by
  obtain ⟨p,hp⟩ := h.exhaust hg ht hu
  let f (n : ℕ) (k : ℝ) := (p n).transmission k / (4*t^2*k^2)
  have hm (n : ℕ) : Measurable (f n) := (p n).measurable.div (by fun_prop)
  refine measurable_of_tendsto_metrizable
    (f := fun n => (Ioi (0:ℝ)).indicator (f n))
    (fun n => (hm n).indicator measurableSet_Ioi) (tendsto_pi_nhds.mpr ?_)
  intro k
  by_cases hk : k ∈ Ioi (0:ℝ)
  · have hk' : 0 < k := hk
    simp only [indicator_of_mem hk,f]
    have he := (hp k hk).div_const (4*t^2*k^2)
    rw [unscale,mul_div_cancel_left₀ _ (by positivity)] at he
    exact he
  · simp only [indicator_of_notMem hk]
    exact tendsto_const_nhds

theorem log_integral (hg : Speed g t) (ht : 0 < t) (hu : ∀ r > t, g r ≤ 1-t/r) :
    IntegrableOn (fun k => -log (unscale t D k)) (Ioi 0) ∧
    (∫ k in Ioi 0, -log (unscale t D k)) ≤ π/(4*t) := by
  obtain ⟨p,hp⟩ := h.exhaust hg ht hu
  have he : 4*π*t/(4*π) = t := by field_simp
  have hp' (n : ℕ) : PoissonLead (4*π*t/(4*π)) (n+1) ((p n).transmission) :=
    he.symm ▸ (p n).poissonLead (by positivity)
  have hh := log_budget (τ := 4*π*t) (by positivity) hp' hp
    (fun k hk => (h.transmission_bounds ht k hk).1)
  rwa [show π^2/(4*π*t) = π/(4*t) by field_simp] at hh

theorem integrable (hg : Speed g t) (ht : 0 < t) (hu : ∀ r > t, g r ≤ 1-t/r) :
    IntegrableOn (fun k => D k*weight k) (Ioi 0) := by
  let G := unscale t ((Ioi (0:ℝ)).indicator D)
  have hm := h.measurable hg ht hu
  have hm' : Measurable G := by unfold G unscale; fun_prop
  have hp (k : ℝ) (hk : 0 < k) : G k ∈ Ioc 0 1 := by
    simpa only [G,unscale,indicator_of_mem (show k ∈ Ioi (0:ℝ) from hk)]
      using h.transmission_bounds ht k hk
  refine IntegrableOn.congr_fun ((integrable_transmission hm' hp).div_const
    (4*t^2*(π^4/15))) ?_ measurableSet_Ioi
  intro k hk
  have hk' : 0 < k := hk
  dsimp only [G,unscale,weight,f₀,Spectrum.p]
  rw [indicator_of_mem hk]
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hk')
  field_simp

end PhysicalSpectrum

/-- Spherical luminosity in the hot range, directly from the exterior and
free-end wave conditions. Measurability and integrability follow from these. -/
theorem hot_physical (e : Exterior) (hτ : 0.65 ≤ e.τ) {D : ℝ → ℝ}
    (h : PhysicalSpectrum (thermal e (e.τ/(4*π))) (e.τ/(4*π)) D) :
    1.1275 < luminosity D ∧ 1+e.τ/8 < luminosity D := by
  have ht := div_pos e.temperature.1 (by positivity : 0 < 4*π)
  obtain ⟨p,hp⟩ := h.exhaust (thermal_speed e ht) ht (thermal_envelope e ht)
  have he := hot_of_leads (τ := e.τ) ⟨hτ,e.temperature.2⟩ p hp
  have heq : luminosity (scalar e.τ (unscale (e.τ/(4*π)) D)) = luminosity D := by
    unfold luminosity Spectrum.total
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k hk
    have hk' : 0 < k := hk
    dsimp only [scalar,unscale]
    rw [mul_pow,mul_assoc (4:ℝ) ((e.τ/(4*π))^2),mul_div_cancel_left₀ _
      (by positivity)]
  rwa [heq] at he

end HawkingRadiation.Uniform
