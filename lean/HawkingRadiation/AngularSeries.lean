import HawkingRadiation.HotPhysicalExterior
import HawkingRadiation.Infimum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Angular transmission and the Planck average

The index starts at one. A fourth-power majorant in frequency, with
inverse fourth-power decay in angular order, suffices on the entire
positive axis. This avoids an exchange of asymptotic expansions with
the angular series or with an improper integral. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

open HawkingRadiation.Uniform

structure Spectrum where
  Γ : ℕ → ℝ → ℝ
  nonneg : ∀ l, 1 ≤ l → ∀ w, 0 < w → 0 ≤ Γ l w
  measurable : ∀ l, 1 ≤ l → Measurable (Γ l)

def D (s : Spectrum) (l : ℕ) (w : ℝ) := s.Γ l w/(4*w^2)
def term (s : Spectrum) (w : ℝ) (n : ℕ) := (2*(n+1:ℝ)+1)*D s (n+1) w
def higher (s : Spectrum) (w : ℝ) := ∑' n, term s w n
def partialPower (s : Spectrum) (e : Exterior) :=
  ∫ k in Ioi 0, higher s (horizonScale e*k)*weight k

def totalP (Γ : Exterior → Spectrum) (e : Exterior) :=
  luminosity (exteriorSpectrum e) + partialPower (Γ e) e

def Bound (s : Spectrum) (C τ : ℝ) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ w : ℝ, 0 < w →
    D s l w ≤ C*w^2*(w+τ)^2/(l:ℝ)^4

variable {s : Spectrum} {e : Exterior} {C τ w : ℝ}

lemma term_nonneg (s : Spectrum) (hw : 0 < w) (n : ℕ) : 0 ≤ term s w n := by
  have hp := s.nonneg (n+1) (by omega) w hw
  unfold term D
  positivity

lemma higher_nonneg (s : Spectrum) (hw : 0 < w) : 0 ≤ higher s w :=
  tsum_nonneg (term_nonneg s hw)

lemma higher_measurable (s : Spectrum) : Measurable (higher s) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.mul ((s.measurable (n+1) (by omega)).div (by fun_prop))

theorem total_ge (Γ : Exterior → Spectrum) (e : Exterior) :
    luminosity (exteriorSpectrum e) ≤ totalP Γ e := by
  refine le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi ?_)
  intro k hk
  exact mul_nonneg (higher_nonneg _ (mul_pos (horizonScale_pos e) hk)) (weight_pos hk).le

theorem total_nonneg (Γ : Exterior → Spectrum) (e : Exterior) :
    0 ≤ totalP Γ e - luminosity (exteriorSpectrum e) := sub_nonneg.mpr (total_ge Γ e)

def majorant (n : ℕ) := 1/(n+1:ℝ)^3
def factor := 3 * ∑' n, majorant n

lemma summable_majorant : Summable majorant := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  unfold majorant
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

lemma factor_nonneg : 0 ≤ factor :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by unfold majorant; positivity)

lemma Bound.term_le (h : Bound s C τ) (hw : 0 < w) (n : ℕ) :
    term s w n ≤ 3*(C*w^2*(w+τ)^2)*majorant n := by
  have hu := h (n+1) (by omega) w hw
  have hd : 0 ≤ D s (n+1) w := div_nonneg
    (s.nonneg _ (by omega) _ hw) (by positivity)
  push_cast at hu
  unfold term majorant
  refine (mul_le_mul_of_nonneg_right
    (show 2*(n+1:ℝ)+1 ≤ 3*(n+1:ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) n)]) hd).trans ?_
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  field_simp

theorem Bound.summable (h : Bound s C τ) (hw : 0 < w) :
    Summable (term s w) :=
  Summable.of_nonneg_of_le (term_nonneg _ hw) (h.term_le hw)
    (summable_majorant.mul_left _)

theorem Bound.sum_le (h : Bound s C τ) (hw : 0 < w) :
    higher s w ≤ factor*(C*w^2*(w+τ)^2) := by
  refine ((h.summable hw).tsum_le_tsum (h.term_le hw) (summable_majorant.mul_left _)).trans_eq ?_
  rw [tsum_mul_left,factor]
  ring

def planck (k : ℝ) := k^2*(k+1)^2*weight k
def budget := ∫ k in Ioi 0, planck k

theorem planck_integrable : IntegrableOn planck (Ioi 0) := by
  refine (((weight_moment 4).add ((weight_moment 3).const_mul 2)).add
    (weight_moment 2)).congr (.of_forall fun k => ?_)
  simp only [Pi.add_apply,planck]
  ring

theorem Bound.planck_le (h : Bound s C e.τ) (hC : 0 ≤ C) {k : ℝ} (hk : 0 < k) :
    higher s (horizonScale e*k)*weight k ≤ factor*C*e.τ^4*planck k := by
  have ht := e.temperature.1
  have hh := horizonScale_pos e
  have hw : horizonScale e*k ≤ e.τ*k := by
    refine mul_le_mul_of_nonneg_right ?_ hk.le
    rw [horizonScale,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right ht.le (by linarith [Real.pi_gt_three])
  have hf := factor_nonneg
  have hp := weight_pos hk
  refine (mul_le_mul_of_nonneg_right (h.sum_le (mul_pos hh hk)) hp.le).trans ?_
  calc
    _ ≤ factor*(C*(e.τ*k)^2*(e.τ*k+e.τ)^2)*weight k := by gcongr
    _ = _ := by unfold planck; ring

theorem Bound.integrable (h : Bound s C e.τ) (hC : 0 ≤ C) :
    IntegrableOn (fun k => higher s (horizonScale e*k)*weight k) (Ioi 0) := by
  have hm := higher_measurable s
  have hp : Measurable weight := by unfold weight HawkingRadiation.Spectrum.p; fun_prop
  refine (planck_integrable.const_mul (factor*C*e.τ^4)).mono'
    (Measurable.aestronglyMeasurable (((higher_measurable s).comp
      (show Measurable (fun k => horizonScale e*k) by fun_prop)).mul hp)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_of_nonneg (mul_nonneg (higher_nonneg s
    (mul_pos (horizonScale_pos e) hk)) (weight_pos hk).le)]
  exact h.planck_le hC hk

theorem Bound.power (h : Bound s C e.τ) (hC : 0 ≤ C) :
    partialPower s e ≤ factor*C*e.τ^4*budget := by
  unfold budget
  rw [← integral_const_mul]
  exact setIntegral_mono_on (h.integrable hC) (planck_integrable.const_mul _)
    measurableSet_Ioi (fun _ hk => h.planck_le hC hk)

theorem reference_limit_of_bound {Γ : Exterior → Spectrum} (hC : 0 ≤ C)
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Bound (Γ (reference τ)) C (reference τ).τ) :
    Tendsto (fun τ => (totalP Γ (reference τ)-luminosity (exteriorSpectrum (reference τ)))/τ^2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ((ht.pow 2).const_mul (factor*C)).mul_const budget
  norm_num only [zero_pow,mul_zero,zero_mul] at hu
  refine squeeze_zero' (.of_forall fun τ =>
    div_nonneg (total_nonneg Γ _) (sq_nonneg _)) ?_ hu
  filter_upwards [h,reference_temperature,self_mem_nhdsWithin] with τ hh he hp
  have hh' := hh.power hC
  rw [he] at hh'
  rw [totalP,add_sub_cancel_left,div_le_iff₀ (pow_pos (show 0 < τ from hp) 2)]
  exact hh'.trans_eq (by ring)

end HawkingRadiation.Angular
