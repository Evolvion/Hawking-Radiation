import HawkingRadiation.PrecisionQuantileResponses

/-! # Kernel replay of the two Planck quartiles -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Quartile

open HawkingRadiation.Uniform.Warm

/-- Each cut is expressed in units of 10⁻¹⁷, as are the proposed
bounds on the two responses. -/
def check (j a b u₀ u₁ v₀ v₁ : ℕ) :=
  safe a ∧ safe b ∧
  (ratio massBox (4-j) 4).2 ≤ (momentBox a 0).1 ∧
  (momentBox b 0).2 ≤ (ratio massBox (4-j) 4).1 ∧
  u₀*10^23 ≤ (U b).1 ∧ (U a).2 ≤ u₁*10^23 ∧
  v₀*10^23 ≤ (V a).1 ∧ (V b).2 ≤ v₁*10^23

instance (j a b u₀ u₁ v₀ v₁ : ℕ) : Decidable (check j a b u₀ u₁ v₀ v₁) := by
  unfold check
  infer_instance

lemma cut_eq (n : ℕ) : cut n = val (n*10^23) := by
  unfold cut val S
  push_cast
  ring

theorem check_ok {j a b u₀ u₁ v₀ v₁ : ℕ}
    (hj : (j:ℝ)/4 ∈ Ioo (0:ℝ) 1) (ha : 2 ≤ cut a) (hb : 2 ≤ cut b)
    (hc : check j a b u₀ u₁ v₀ v₁) :
    let x := quantile ((j:ℝ)/4) hj
    x ∈ Icc (cut a) (cut b) ∧ R x ∈ Icc (cut u₀) (cut u₁) ∧ R2 x ∈ Icc (cut v₀) (cut v₁) := by
  obtain ⟨hl,hu,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc
  have he := locate hj ha hb h₁ h₂
  have hp := (quantile_spec hj).1
  have h₀ : 0 < cut a := by linarith
  have h₇ : 0 < cut b := by linarith
  have val_mono {l r : ℕ} (h : l ≤ r) : val l ≤ val r :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le
  refine ⟨he,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [cut_eq u₀]
    exact ((val_mono h₃).trans (U_ok hu hb).1).trans
      (R_strictAntiOn.antitoneOn hp h₇ he.2)
  · rw [cut_eq u₁]
    exact (R_strictAntiOn.antitoneOn h₀ hp he.1).trans
      ((U_ok hl ha).2.trans (val_mono h₄))
  · rw [cut_eq v₀]
    exact ((val_mono h₅).trans (V_ok hl ha).1).trans
      (R2_strictMonoOn.monotoneOn h₀ hp he.1)
  · rw [cut_eq v₁]
    exact (R2_strictMonoOn.monotoneOn hp h₇ he.2).trans
      ((V_ok hu hb).2.trans (val_mono h₆))

def x1 := quantile (1/4) (by norm_num)
def x3 := quantile (3/4) (by norm_num)

theorem first :
    x1 ∈ Icc 2.34018594368451833 2.34018594368451834 ∧
    R x1 ∈ Icc 1.12709131442323400 1.12709131442323440 ∧
    R2 x1 ∈ Icc 0.43083607860889254 0.43083607860889257 := by
  have ht := check_ok (j := 1) (a := 234018594368451833) (b := 234018594368451834)
    (u₀ := 112709131442323400) (u₁ := 112709131442323440)
    (v₀ := 43083607860889254) (v₁ := 43083607860889257)
    (by norm_num) (by norm_num [cut]) (by norm_num [cut]) (by decide +kernel)
  norm_num [cut,x1] at ht ⊢
  exact ht

theorem third :
    x3 ∈ Icc 4.96552614611152877 4.96552614611152878 ∧
    R x3 ∈ Icc 1.05837621385393360 1.05837621385393390 ∧
    R2 x3 ∈ Icc 0.55130693936683030 0.55130693936683033 := by
  have ht := check_ok (j := 3) (a := 496552614611152877) (b := 496552614611152878)
    (u₀ := 105837621385393360) (u₁ := 105837621385393390)
    (v₀ := 55130693936683030) (v₁ := 55130693936683033)
    (by norm_num) (by norm_num [cut]) (by norm_num [cut]) (by decide +kernel)
  norm_num [cut,x3] at ht ⊢
  exact ht

end HawkingRadiation.Spectrum.Quartile
