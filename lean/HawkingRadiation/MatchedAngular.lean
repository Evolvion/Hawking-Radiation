import HawkingRadiation.AngularCanonical
import HawkingRadiation.LeadingCanonical
import HawkingRadiation.MatchedAngularMode

/-! # Uniform quartic control of the complete higher-mode power -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular Asymptotics

namespace Profile

variable {e : Exterior} {α β b δ μ : ℝ} (h : Profile e α β b δ μ)
include h

/-- The angular estimate holds for every positive frequency. It is
summable after multiplication by the mode multiplicity. -/
theorem angular_bound : Bound (spectrum e) (Barrier.constant α β b) e.τ := by
  intro l hl w hw
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl₀ := zero_lt_one.trans_le hl'
  have he : 2 ≤ eigen l := by unfold eigen; nlinarith
  obtain ⟨z⟩ := scattering e (eigen l) hw
  have hb : 0 < energy e (eigen l) w + 2*w^2 := by
    linarith only [z.lower,sq_pos_of_pos hw]
  change 4*w^2/(energy e (eigen l) w+2*w^2)/(4*w^2) ≤ _
  rw [div_right_comm,div_self (by positivity),div_le_div_iff₀ hb (by positivity),one_mul]
  refine le_trans ?_ (Barrier.mode h hw he z)
  rw [show (l:ℝ)^4 = ((l:ℝ)^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (by unfold eigen; nlinarith) 2

/-- All dependence on the matching family enters through α, β and b. -/
theorem angular_quartic :
    Angular.power e - sphericalPower e ≤ factor*Barrier.constant α β b*e.τ^4*budget := by
  rw [Angular.power,totalP,sphericalPower,add_sub_cancel_left]
  exact h.angular_bound.power (Barrier.constant_nonneg h)

end Profile

variable {ι : Type*} {l : Filter ι} {e : ι → Exterior} {α β b : ℝ}

/-- The charge and mass may vary independently along the family. -/
theorem angular_isBigO (hh : ∀ᶠ i in l, ∃ δ μ, Profile (e i) α β b δ μ) :
    (fun i => Angular.power (e i)-sphericalPower (e i)) =O[l] (fun i => (e i).τ^4) := by
  refine isBigO_iff.mpr ⟨factor*Barrier.constant α β b*budget,?_⟩
  filter_upwards [hh] with i hi
  obtain ⟨δ,μ,h⟩ := hi
  rw [Real.norm_of_nonneg (show 0 ≤ Angular.power (e i)-sphericalPower (e i)
    from Angular.power_nonneg _),Real.norm_of_nonneg (by positivity : 0 ≤ (e i).τ^4)]
  exact h.angular_quartic.trans_eq (by ring)

theorem angular_limit (hh : ∀ᶠ i in l, ∃ δ μ, Profile (e i) α β b δ μ)
    (ht : Tendsto (fun i => (e i).τ) l (𝓝 0)) :
    Tendsto (fun i => (Angular.power (e i)-sphericalPower (e i))/(e i).τ^2) l (𝓝 0) := by
  have hu := ((ht.pow 2).const_mul (factor*Barrier.constant α β b)).mul_const budget
  norm_num only [zero_pow,mul_zero,zero_mul] at hu
  refine squeeze_zero' (.of_forall fun i =>
    div_nonneg (Angular.power_nonneg (e i)) (sq_nonneg _)) ?_ hu
  filter_upwards [hh] with i hi
  obtain ⟨δ,μ,h⟩ := hi
  rw [div_le_iff₀ (pow_pos (e i).temperature.1 2)]
  exact h.angular_quartic.trans_eq (by ring)

end HawkingRadiation.Matched
