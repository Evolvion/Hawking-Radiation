import HawkingRadiation.Finite
import HawkingRadiation.SecondOrder
import HawkingRadiation.QuantileLog

/-! # Thermal normalization of the quadratic expansion

The input for a fixed exterior family is a scattering expansion in
uncollected thermal contributions. In particular the regularized
Binet term is still present. The coefficient uses log(1/τ).
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

def quadraticPart (P : ℝ → ℝ) (σ κ τ : ℝ) :=
  (P τ - 1 - σ*τ)/τ^2 - κ*log (1/τ)

def Expansion (P : ℝ → ℝ) (σ κ γ : ℝ) : Prop :=
  Tendsto (quadraticPart P σ κ) (𝓝[>] 0) (𝓝 γ)

/-- Uncollected thermal terms. The parameter ε is the regulator in
the Binet integral. Only its limiting value is prescribed. -/
def ScatteringExpansion (P : ℝ → ℝ) (μ A b ν M : ℝ) : Prop :=
  ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun τ => (P τ - 1 - Spectrum.powerSlope μ A * τ)/τ^2 -
      (Finite.bPlus μ ν + Finite.bMinus A b)/2 *
        Finite.average (fun a => a^2)*log (1/τ) -
      Finite.thermalContributions μ A b ν M (ε τ)/4) (𝓝[>] 0) (𝓝 0)

variable {P Q : ℝ → ℝ} {μ A b ν M σ κ γ : ℝ}

theorem ScatteringExpansion.collect (h : ScatteringExpansion P μ A b ν M) :
    Expansion P (Finite.sigma μ A Finite.meanA) (Finite.kappa μ A b ν)
      (Finite.gamma μ A b ν M Finite.meanA Finite.dZero) := by
  obtain ⟨ε,hε,he⟩ := h
  have hc := ((Finite.tendsto_thermalContributions μ A b ν M).comp hε).div_const 4
  have hu := he.add hc
  rw [zero_add, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hu
  apply hu.congr'
  filter_upwards with τ
  rw [quadraticPart, Function.comp_apply, sub_add_cancel, Finite.average_second,
    slope_eq_sigma,Finite.meanA,show Finite.zetaFive = Support.zetaFive by rfl,Finite.kappa,Finite.h]
  ring

theorem ScatteringExpansion.RN (h : ScatteringExpansion P 2 1 0 1 9) :
    Expansion P 3 (20/7) ((17 + (22-4*π^2/3)*Finite.h - 24*Finite.dZero)/4) := by
  have he := h.collect
  rw [Finite.sigma_RN, Finite.kappa_RN] at he
  rwa [← Finite.gamma_RN Finite.meanA, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]

def kappaStar (b : ℝ) := Finite.kappa muStar AStar b 0
def gammaStar (b M : ℝ) := Finite.gamma muStar AStar b 0 M Finite.meanA Finite.dZero

theorem ScatteringExpansion.optimal (h : ScatteringExpansion P muStar AStar b 0 M) :
    Expansion P sigmaStar (kappaStar b) (gammaStar b M) := by
  have he := h.collect
  have hs : Finite.sigma muStar AStar Finite.meanA = sigmaStar := by
    rw [Finite.meanA, show Finite.zetaFive = Support.zetaFive by rfl, ← slope_eq_sigma, slope_eq_cost]
    rfl
  rw [hs] at he
  exact he

theorem Expansion.linear (h : Expansion P σ κ γ) :
    Tendsto (fun τ => (P τ-1)/τ) (𝓝[>] 0) (𝓝 σ) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (continuous_mul_log.continuousAt.tendsto.comp ht).neg
  simp only [Function.comp_def, zero_mul, neg_zero] at hl
  have hu := (((Tendsto.mul h ht).add (hl.const_mul κ)).add_const σ)
  rw [mul_zero,mul_zero,add_zero,zero_add] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have ht' : 0 < τ := hτ
  rw [quadraticPart,one_div,log_inv]
  field_simp
  ring

theorem Expansion.power (h : Expansion P σ κ γ) : Tendsto P (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (h.linear.mul ht).add_const 1
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [div_mul_cancel₀ _ (show 0 < τ from hτ).ne',sub_add_cancel]

theorem Expansion.transfer (h : Expansion P σ κ γ)
    (hd : Tendsto (fun τ => (Q τ-P τ)/τ^2) (𝓝[>] 0) (𝓝 0)) :
    Expansion Q σ κ γ := by
  have hh := Tendsto.add h hd
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with τ
  unfold quadraticPart
  ring

end HawkingRadiation
