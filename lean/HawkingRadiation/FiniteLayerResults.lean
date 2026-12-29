import HawkingRadiation.FiniteLayerBand

/-! # The smooth layer comparisons and the outer crossing -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace HawkingRadiation.FiniteLayer

/-- Strict comparison at a stated power is inherited by the infimum. -/
theorem below {e : Exterior} {τ : ℝ} (ha : e.asymptotic) (ht : e.τ = τ)
    (hp : sphericalPower e < Charged.power τ) :
    classPower Exterior.asymptotic sphericalPower τ < Charged.power τ := by
  refine lt_of_le_of_lt (csInf_le ⟨0,?_⟩ ⟨e,ha,ht,rfl⟩) hp
  rintro _ ⟨f,_,_,rfl⟩
  exact Angular.sphere_nonneg f

theorem near_horizon (h : hotBand ∈ Ioo (-12614:ℝ) (-12586)) :
    Layer.Smooth inside ∧ inside.asymptotic ∧ inside.τ = 9/10 ∧
    1000000000*(sphericalPower inside-Charged.power (9/10)) ∈ Ioo (-1262:ℝ) (-1258) ∧
    classPower Exterior.asymptotic sphericalPower (9/10) < Charged.power (9/10) := by
  obtain ⟨hs,ha,ht⟩ := inside_physical
  exact ⟨hs,ha,ht,hot_comparison h,below ha ht (by linarith only [(hot_comparison h).2])⟩

theorem outer_lower (h : outerBand 0.002 0.056 ∈ Ioo (-48819:ℝ) (-48741)) :
    1000000000*(sphericalPower (outerModel 0.002 0.056)-Charged.power 0.056)
      ∈ Ioo (-4882:ℝ) (-4874) ∧
    classPower Exterior.asymptotic sphericalPower 0.056 < Charged.power 0.056 := by
  have hl : (0.002:ℝ) ∈ Icc (0:ℝ) 0.002 := by norm_num
  have ht : (0.056:ℝ) ∈ Icc (0.056:ℝ) 0.0568 := by norm_num
  obtain ⟨_,ha,he⟩ := outer_physical hl ht
  have hp := outer_comparison (l := -4882) (u := -4874) hl ht (by norm_num at h ⊢; exact h)
  exact ⟨hp,below ha he (by linarith only [hp.2])⟩

theorem outer_left (h : outerBand 0.0001 0.05675 ∈ Ioo (-159:ℝ) (-81)) :
    1000000000*(sphericalPower (outerModel 0.0001 0.05675)-Charged.power 0.05675)
      ∈ Ioo (-16:ℝ) (-8) := by
  apply outer_comparison (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem outer_right (h : outerBand 0.0001 0.05680 ∈ Ioo (141:ℝ) 219) :
    1000000000*(sphericalPower (outerModel 0.0001 0.05680)-Charged.power 0.05680)
      ∈ Ioo (14:ℝ) 22 := by
  apply outer_comparison (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- This is a crossing of one smooth family. The hypotheses are two
band enclosures, not assumptions about a global minimizing geometry. -/
theorem crossing (ha : outerBand 0.0001 0.05675 ∈ Ioo (-159:ℝ) (-81))
    (hb : outerBand 0.0001 0.05680 ∈ Ioo (141:ℝ) 219) :
    ∃ τ ∈ Ioo (0.05675:ℝ) 0.05680, Layer.Smooth (outerModel 0.0001 τ) ∧
      (outerModel 0.0001 τ).asymptotic ∧ (outerModel 0.0001 τ).τ = τ ∧
      sphericalPower (outerModel 0.0001 τ) = Charged.power τ := by
  have hl : (0.0001:ℝ) ∈ Icc (0:ℝ) 0.002 := by norm_num
  have hsub : Icc (0.05675:ℝ) 0.05680 ⊆ Icc (0.056:ℝ) 0.0568 :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  obtain ⟨τ,hτ,ht,hp⟩ := Response.outer_layer_crossing (e := outerModel 0.0001)
    (fun _ hx => (outer_physical hl (hsub hx)).2.2)
    ((speed_continuous hl).mono (prod_mono hsub (Subset.refl _)))
    (by linarith only [(outer_left ha).2]) (by linarith only [(outer_right hb).1])
  obtain ⟨hs,hf,_⟩ := outer_physical hl (hsub (Ioo_subset_Icc_self hτ))
  exact ⟨τ,hτ,hs,hf,ht,hp⟩

end HawkingRadiation.FiniteLayer
