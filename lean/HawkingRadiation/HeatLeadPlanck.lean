import HawkingRadiation.HeatLeadLimit
import HawkingRadiation.Heat

/-! # Spectral and thermal consequences of wall comparison

The continuous heat kernel and its integrability against every positive
Laplace damping follow from the Planck-integrable density and the
normalized decaying resolvent representation. The only differential
equations needed here are at positive, real Laplace energies.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

variable {a x u : ℝ} {v f q K N : ℝ → ℝ}

theorem Decaying.wall_pos (h : Decaying a v f q x) (hv : ∀ r, a < r → 0 < v r) :
    0 < f a := by
  have hh := h.product_nonneg (r := a) le_rfl
  rw [h.start,mul_one] at hh
  by_contra! hle
  have ha := hh.antisymm hle
  have he : ∀ᶠ r in 𝓝[>] a, 0 < q r := by
    have hc : ContinuousWithinAt q (Ioi a) a :=
      (h.cQ a (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    exact hc.tendsto.eventually_const_lt (by rw [h.start]; norm_num)
  obtain ⟨r,hq,hr⟩ := (he.and (show ∀ᶠ r in 𝓝[>] a, a < r from self_mem_nhdsWithin)).exists
  have hr' : a < r := hr
  have h₀ : f r * q r = 0 := by
    have hu := h.product_anti (mem_Ici.mpr le_rfl) hr'.le hr'.le
    exact (hu.trans_eq (by simp [← ha])).antisymm (h.product_nonneg hr'.le)
  have hm : IsLocalMin (fun y => f y * q y) r := by
    filter_upwards [eventually_gt_nhds hr'] with y hy
    exact h₀.le.trans (h.product_nonneg hy.le)
  have hz := hm.hasDerivAt_eq_zero ((h.dU r hr').fun_mul (h.dQ r hr'))
  have hf := (mul_eq_zero.mp h₀).resolve_right hq.ne'
  rw [hf,zero_mul,add_zero] at hz
  have hv' := hv r hr'
  have hp := h.left.trans hr'
  exact (mul_ne_zero (neg_ne_zero.mpr (by positivity)) hq.ne') hz

theorem Represents.transformable (h : Represents a v K) (hv : ∀ r, a < r → 0 < v r) :
    Transformable K := by
  intro y hy
  obtain ⟨f,q,hd,he⟩ := h y hy
  by_contra hi
  rw [laplace,integral_undef hi] at he
  exact (hd.wall_pos hv).ne' he

private def ratio (u k : ℝ) := (π^4/15)*exp (-u*k^2)*((exp k-1)/k)

private theorem ratio_bdd (hu : 0 < u) {k : ℝ} (hk : 0 < k) :
    ‖ratio u k‖ ≤ (π^4/15)*exp (1/(4*u)) := by
  have hp := Spectrum.exp_sub_one_pos hk
  have hm : (exp k - 1)/k ≤ exp k := by
    rw [div_le_iff₀ hk]
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-k)) (exp_pos k).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h₁
    linarith only [h₁]
  have he : -u*k^2+k ≤ 1/(4*u) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (2*u*k-1)]
  unfold ratio
  rw [norm_of_nonneg (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans
    (by rw [← exp_add]; exact exp_le_exp.mpr he)

/-- Planck integrability controls every Gaussian damping, including
the behavior at zero, even for signed spectra. -/
theorem gaussian_integrable (hp : IntegrableOn (fun k => N k * weight k) (Ioi 0))
    (hu : 0 < u) :
    IntegrableOn (fun k => N k * k^2 * exp (-u*k^2)) (Ioi 0) := by
  have hm : Measurable (ratio u) := by unfold ratio; fun_prop
  have hi := hp.integrable.mul_bdd (c := (π^4/15)*exp (1/(4*u))) hm.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact ratio_bdd hu hk)
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  have he := Spectrum.exp_sub_one_pos hk'
  unfold ratio weight Spectrum.p
  field_simp

def diagonal (N : ℝ → ℝ) (u : ℝ) :=
  (2/π) * ∫ k in Ioi 0, N k * k^2 * exp (-u*k^2)

theorem diagonal_continuous (hp : IntegrableOn (fun k => N k * weight k) (Ioi 0)) :
    ContinuousOn (diagonal N) (Ioi 0) := by
  intro u hu
  have hu' : 0 < u := hu
  have hv : 0 < u/2 := by positivity
  have he := eventually_gt_nhds (show u/2 < u by linarith)
  have hi := (gaussian_integrable hp hv).integrable
  refine ContinuousAt.continuousWithinAt ?_
  unfold diagonal
  apply ContinuousAt.const_mul
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · filter_upwards [he] with t ht
    exact (gaussian_integrable hp (hv.trans ht)).integrable.aestronglyMeasurable
  · filter_upwards [he] with t ht
    refine Eventually.of_forall fun k => ?_
    rw [norm_mul, norm_mul (_ * k^2), norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg ht.le) (sq_nonneg k))) (norm_nonneg _)
  · exact Eventually.of_forall fun k => (show ContinuousAt
      (fun t => N k * k^2 * exp (-t*k^2)) u by fun_prop)

/-- Heat comparison and its Planck consequence in the same normalization.
The spectral hypotheses identify full diagonal resolvents with the
Laplace transforms of the two spectral integrals. -/
theorem lead_planck_order {w N₁ N₂ : ℝ → ℝ} {B : ℕ → ℝ}
    {U Q : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hB : Tendsto B atTop atTop) (hp : ∀ n, Path a (B n) v w (U n) (Q n))
    (hv : ∀ r, a < r → 0 < v r)
    (h₁ : Represents a v (diagonal N₁))
    (h₂ : Represents a (fun r => v r + w r) (diagonal N₂))
    (hi : IntegrableOn (fun k => N₁ k * weight k) (Ioi 0))
    (hj : IntegrableOn (fun k => N₂ k * weight k) (Ioi 0)) :
    (∀ u : ℝ, 0 < u → diagonal N₁ u ≤ diagonal N₂ u) ∧
      (∫ k in Ioi 0, N₁ k * weight k) ≤ ∫ k in Ioi 0, N₂ k * weight k := by
  have hw (r : ℝ) (hr : a < r) : 0 < v r + w r := by
    obtain ⟨n,hn⟩ := (hB.eventually (eventually_ge_atTop r)).exists
    exact add_pos_of_pos_of_nonneg (hv r hr) ((hp n).nonneg r ⟨hr.le,hn⟩)
  have he (u : ℝ) (hu : 0 < u) : diagonal N₁ u ≤ diagonal N₂ u :=
    half_line_heat_order hB hp h₁ h₂ (h₁.transformable hv) (h₂.transformable hw)
      (diagonal_continuous hi) (diagonal_continuous hj) hu
  refine ⟨he, planck_order hi hj (fun _ => gaussian_integrable hi)
    (fun _ => gaussian_integrable hj) ?_⟩
  intro u hu
  exact le_of_mul_le_mul_left (he u hu) (by positivity : 0 < 2/π)

end HawkingRadiation.Heat
