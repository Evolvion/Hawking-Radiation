import HawkingRadiation.StabilityPower

/-! # Quantitative stability of each supporting inequality -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

/-- The nonzero upper bound can approach the exact defect from above.
This also covers zero defect with no nonsaturation assumption. -/
theorem Cuts.rate (h : Cuts e a ρ) (hd : defect e a ρ < (1/1000000000)^6)
    (n : ℕ) (hu : ∀ t, SmallDefect e a ρ t → y ≤ stabilityConstant ρ*t^n) :
    y ≤ stabilityConstant ρ*(defect e a ρ)^((n:ℝ)/6) := by
  let s := (defect e a ρ)^((1:ℝ)/6)
  have hp : 0 ≤ s := Real.rpow_nonneg h.nonneg _
  have hs : s^6 = defect e a ρ := by
    unfold s
    rw [← Real.rpow_mul_natCast h.nonneg]
    norm_num
  have ht : s < 1/1000000000 := by
    by_contra! hbad
    exact hd.not_ge (hs ▸ pow_le_pow_left₀ (by norm_num) hbad 6)
  have he : s^n = (defect e a ρ)^((n:ℝ)/6) := by
    unfold s
    rw [← Real.rpow_mul_natCast h.nonneg]
    ring_nf
  rw [← he]
  have hl : Tendsto (fun u : ℝ => stabilityConstant ρ*u^n) (𝓝[>] s)
      (𝓝 (stabilityConstant ρ*s^n)) :=
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi s) (tendsto_id (x := 𝓝 s))).pow n).const_mul _
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu'
  exact hu u ⟨h,hp.trans_lt hu'.1,hu'.2.le,hs.ge.trans (pow_le_pow_left₀ hp hu'.1.le 6)⟩

/-- All three rates, with the same constant independent of the inner
radius, exterior and any lower bound for the metric coefficient f. -/
theorem finite_stability (ρ : ℝ) (hρ : 60 ≤ ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (e : Exterior) (a : ℝ), Cuts e a ρ →
      0 ≤ defect e a ρ ∧ (defect e a ρ < η₀ →
        |e.Mg ρ-frameM| + |e.A a-frameA| ≤ C*√(defect e a ρ) ∧
        (∀ r ∈ Icc a ρ, fieldError e r ≤ C*(defect e a ρ)^((1:ℝ)/3)) ∧
        (∫ r in Icc a ρ, e.V r/r) ≤ C*defect e a ρ) := by
  refine ⟨stabilityConstant ρ,stabilityConstant_pos hρ,(1/1000000000)^6,by positivity,?_⟩
  intro e a h
  refine ⟨h.nonneg,?_⟩
  intro hd
  refine ⟨?_,?_,?_⟩
  · rw [Real.sqrt_eq_rpow,show (1:ℝ)/2 = (↑(3:ℕ):ℝ)/6 by norm_num]
    exact h.rate hd 3 (fun _ ht => ht.endpoints)
  · intro r hr
    rw [show (1:ℝ)/3 = (↑(2:ℕ):ℝ)/6 by norm_num]
    exact h.rate hd 2 (fun _ ht => ht.fields hr)
  have hh := h.rate hd 6 (fun _ ht => ht.stress)
  norm_num at hh
  exact hh

end HawkingRadiation.Stability
