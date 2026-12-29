import HawkingRadiation.FreedomAngular
import HawkingRadiation.ReferenceWaveExpansion
import HawkingRadiation.FreedomTemperature

/-! # Preservation of the sharp power slope by the horizon layer -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {e : ℕ → Exterior} {u R b : ℕ → ℝ} {K : ℝ}

namespace Family

open Match
variable (h : Family e u R b K)
include h

theorem upper_slope :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 sigmaStar) ∧ slope e (sphericalPower ∘ e) ≤ᶠ[atTop] f := by
  let F (n : ℕ) := liftFactor (b n) (dilation (e n) (u n) (R n)) (2*K) (u n)
  let P (n : ℕ) := sphericalPower (reference (u n))
  have hg : Tendsto (fun n => (P n-1)/u n) atTop (𝓝 sigmaStar) :=
    reference_spherical_expansion.linear.comp h.virtual
  have hh := h.factor.slope hg
  have hj := h.zero.const_mul (16*π^2*tailMoment)
  rw [mul_zero] at hj
  have he := (hh.add hj).div h.temperature.value one_ne_zero
  rw [add_zero,div_one] at he
  refine ⟨_,he,?_⟩
  have hl := (h.zero.const_mul (2*K)).mul h.zero.sqrt
  rw [mul_zero,zero_mul] at hl
  filter_upwards [h.scale_bound,hl.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    h.temperature.value.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n hn hs ht
  have hp := h.positive n
  have hτ := (e n).temperature.1
  rw [lt_div_iff₀ hp] at ht
  have hK := h.nonneg
  have hu := (h.exterior n).sphere_le (by positivity) hn hs.le (by linarith)
  change (sphericalPower (e n)-1)/(e n).τ ≤
    ((F n*P n-1)/u n+16*π^2*tailMoment*u n)/((e n).τ/u n)
  refine (div_le_div_of_nonneg_right (sub_le_sub_right hu 1) hτ.le).trans ?_
  unfold F P
  field_simp
  exact le_of_eq (by ring)

theorem spherical :
    Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar) := by
  obtain ⟨f,hf,hle⟩ := h.upper_slope
  refine tendsto_order.mpr ⟨fun _ h' => h.cold.first_order _ h',?_⟩
  intro x hx
  filter_upwards [hle,hf.eventually_lt_const hx] with n hn hn'
  exact hn.trans_lt hn'

theorem power :
    Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar) := by
  have hh := h.spherical.add (angular_limit h.exterior h.virtual h.close)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards with n
  unfold slope
  simp only [Function.comp_apply]
  ring

end Family
end HawkingRadiation.Freedom
