import HawkingRadiation.WallWeightEuler

/-! # Discounted heat comparison at a finite reflecting wall -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

variable {e : Exterior} {a t c₀ c₂ : ℝ} {M N : ℝ → ℝ}

theorem discounted_heat (hi : FinitePower M) (hj : FinitePower N)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (hα : c₂*a^2/(1+c₀*a^2) ≤ 0.005)
    (h : ∀ u, 0 < u → diagonal M u ≤ diagonal N u) :
    discounted M a c₀ c₂ ≤ discounted N a c₀ c₂ := by
  let α := c₂*a^2/(1+c₀*a^2)
  have hα' : 0 ≤ α := by unfold α; positivity
  have hf : Positive (fun k => N k * k^2 - M k * k^2) := by
    intro u hu
    have h₁ := (gaussian_integrable hi hu).integrable
    have h₂' := (gaussian_integrable hj hu).integrable
    simp_rw [sub_mul]
    refine ⟨h₂'.sub h₁, ?_⟩
    rw [integral_sub h₂' h₁]
    exact sub_nonneg.mpr (le_of_mul_le_mul_left (h u hu) (by positivity : 0 < 2/π))
  let G (k : ℝ) := N k/denom a c₀ c₂ k*weight k-M k/denom a c₀ c₂ k*weight k
  have hg : Positive G := by
    have he (k : ℝ) : G k =
        (15/π^4/(1+c₀*a^2))*((N k*k^2-M k*k^2)*(planck k/factor α (k^2))) := by
      have hh : denom a c₀ c₂ k = (1+c₀*a^2)*factor α (k^2) := by
        unfold denom factor α
        field_simp
        ring
      unfold G weight Spectrum.p planck
      rw [hh,← div_div,← div_div]
      ring
    simp_rw [funext he]
    exact ((modified_planck hα' hα).preserve hf).const_mul (by positivity)
  have h₁ := (discounted_integrable hi h₀ h₂ a).integrable
  have h₂' := (discounted_integrable hj h₀ h₂ a).integrable
  have hh := hg.undamped (h₂'.sub h₁)
  unfold G at hh
  rw [integral_sub h₂' h₁] at hh
  exact sub_nonneg.mp hh

theorem speed_bound (ht : 0 < t) (ha : t < a) (hs : thermal e t a ≤ 0.35)
    {r : ℝ} (hr : a ≤ r) :
    thermal e t r ≤ schwarzschild (0.65*a) r := by
  have hp := ht.trans ha
  have hx := (one_lt_div ht).mpr ha
  refine (thermal_speed_order e ht hx (by rwa [mul_div_cancel₀ _ ht.ne'])).trans ?_
  unfold schwarzschild
  refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ (hp.le.trans hr)) _
  rw [Exterior.Mg,← mul_assoc,mul_div_cancel₀ _ ht.ne']
  rw [thermal] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hp.le]

theorem discounted_order (ht : 0 < t) (ha : t < a) (hs : thermal e t a ≤ 0.35)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (hα : c₂*a^2/(1+c₀*a^2) ≤ 0.005) :
    discounted (gainSpectrum a) a c₀ c₂ ≤ discounted (wallSpectrum e t a) a c₀ c₂ := by
  have hp := ht.trans ha
  have hw := wall_data (e := e) ht ha
  have hg := gain_data hp
  have cont {j : ℝ → ℝ} {l : ℝ} (hj : Speed j l) (hl : l < a) :
      ContinuousOn (fun r => (j r)⁻¹) (Ici a) :=
    fun r hu => ((hj.diff (hl.trans_le hu)).continuousAt.inv₀
      (hj.pos (hl.trans_le hu)).ne').continuousWithinAt
  apply discounted_heat hg.finite hw.finite h₀ h₂ hα
  exact (continuous_speed_order hp (cont hg.speed hg.start) (cont hw.speed hw.start)
    (fun _ hu => inv_pos.mpr (hg.speed.pos (hg.start.trans_le hu)))
    (fun _ hu => (inv_le_inv₀ (hg.speed.pos (hg.start.trans_le hu))
      (hw.speed.pos (hw.start.trans_le hu))).mpr (speed_bound ht ha hs hu))
    hg.represents hw.represents hg.finite hw.finite).1

end HawkingRadiation.Uniform.ColdWall
