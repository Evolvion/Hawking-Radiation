import HawkingRadiation.ChargedAngularGrowth
import HawkingRadiation.ChargedExpansion

/-!
# Quartic total contribution of charged angular modes

The estimate holds on the entire positive frequency axis. An inverse
fourth-power bound in angular order controls the whole multiplicity
sum before taking the Planck average.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open Angular

def angularConstant : ℝ := 8*(176*2*2048)^2 + 10000^3

theorem angularConstant_nonneg : 0 ≤ angularConstant := by unfold angularConstant; positivity

variable {e : Exterior} {τ Λ w B : ℝ}

theorem Model.mode (h : Model e τ) (hw : 0 < w) (hΛ : 2 ≤ Λ)
    (z : Scattering e Λ w B) :
    Λ^2 ≤ angularConstant*w^2*(w+τ)^2*(B+2*w^2) := by
  have ht := h.range.1
  have hB := z.lower
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  have hΛ' : 0 < Λ := by linarith
  rcases le_total (w^2) (Λ/10000) with hs|hs
  · obtain ⟨L,R,hc⟩ := h.turning hw hΛ hs
    obtain ⟨X,hX,hq,hu⟩ := hc.transfer hΛ'.le hw z
    have hc' : Column X L R := ⟨hc,hX,hq⟩
    have he := pow_le_pow_left₀ hΛ'.le (h.growth hc' hw hΛ hs) 2
    have hi := mul_le_mul_of_nonneg_left hu (sq_nonneg ((176*2*2048)*(w*(w+τ))))
    have hh : Λ^2 ≤ 8*(176*2*2048)^2*w^2*(w+τ)^2*B := by
      linarith only [he,hi]
    refine hh.trans ?_
    have hf : 8*(176*2*2048:ℝ)^2 ≤ angularConstant :=
      le_add_of_nonneg_right (by positivity)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hh : Λ^2 ≤ 10000^3*w^2*w^2*w^2 := by
      have hu := pow_le_pow_left₀ (by positivity) hs 3
      have hc : Λ^2 ≤ Λ^3 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith only [hu,hc]
    have hf : (10000:ℝ)^3 ≤ angularConstant := le_add_of_nonneg_left (by positivity)
    refine hh.trans ?_
    gcongr <;> linarith [sq_nonneg w]

theorem angular_bound (hτ : τ ∈ Ioc (0:ℝ) (1/4)) :
    Bound (Angular.spectrum (exterior τ)) angularConstant τ := by
  intro l hl w hw
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl₀ := zero_lt_one.trans_le hl'
  have he : 2 ≤ eigen l := by unfold eigen; nlinarith
  obtain ⟨z⟩ := Angular.scattering (exterior τ) (eigen l) hw
  have hb : 0 < Angular.energy (exterior τ) (eigen l) w + 2*w^2 := by
    linarith only [z.lower,sq_pos_of_pos hw]
  change 4*w^2/(Angular.energy (exterior τ) (eigen l) w+2*w^2)/(4*w^2) ≤ _
  rw [div_right_comm,div_self (by positivity),div_le_div_iff₀ hb (by positivity),one_mul]
  refine le_trans ?_ ((model hτ).mode hw he z)
  rw [show (l:ℝ)^4 = ((l:ℝ)^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (by unfold eigen; nlinarith) 2

theorem angular_quartic (hτ : τ ∈ Ioc (0:ℝ) (1/4)) :
    Angular.power (exterior τ) - power τ ≤ factor*angularConstant*τ^4*budget := by
  have hh := angular_bound hτ
  have he := temperature (τ := τ) ⟨hτ.1,by linarith [hτ.2]⟩
  have hu : Bound (Angular.spectrum (exterior τ)) angularConstant (exterior τ).τ := he.symm ▸ hh
  have hp := hu.power angularConstant_nonneg
  rw [he] at hp
  rw [Angular.power, totalP, power, spectrum,add_sub_cancel_left]
  exact hp

theorem angular_limit :
    Tendsto (fun τ => (Angular.power (exterior τ) - power τ)/τ^2) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ((ht.pow 2).const_mul (factor*angularConstant)).mul_const budget
  norm_num only [zero_pow,mul_zero,zero_mul] at hu
  refine squeeze_zero' (.of_forall fun τ =>
    div_nonneg (Angular.power_nonneg (exterior τ)) (sq_nonneg _)) ?_ hu
  filter_upwards [small] with τ hτ
  rw [div_le_iff₀ (pow_pos hτ.1.1 2)]
  exact (angular_quartic hτ.1).trans_eq (by ring)

end HawkingRadiation.Charged

namespace HawkingRadiation

theorem charged_total_expansion :
    Expansion (Angular.power ∘ Charged.exterior)
      3 (20/7) ((17 + (22-4*π^2/3)*Finite.h - 24*Finite.dZero)/4) :=
  charged_spherical_expansion.transfer Charged.angular_limit

end HawkingRadiation
