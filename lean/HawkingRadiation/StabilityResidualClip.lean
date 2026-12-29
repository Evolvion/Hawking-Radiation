import Mathlib.Analysis.Calculus.Deriv.Slope
import HawkingRadiation.Calibration

/-! # One-sided derivatives through the pressure constraints -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Exterior


private theorem min_branch {f g : ℝ → ℝ} {a b r : ℝ}
    (hf : HasDerivWithinAt f a (Ioi r) r) (hg : HasDerivWithinAt g b (Ioi r) r) :
    ∃ d, HasDerivWithinAt (fun x => min (f x) (g x)) d (Ioi r) r ∧
      ((min (f r) (g r) = f r ∧ d = a) ∨ (min (f r) (g r) = g r ∧ d = b)) := by
  rcases lt_trichotomy (f r) (g r) with h | h | h
  · have hh := hf.continuousWithinAt.tendsto.eventually_lt hg.continuousWithinAt.tendsto h
    exact ⟨a,hf.congr_of_eventuallyEq (hh.mono fun _ hx => min_eq_left hx.le)
      (min_eq_left h.le), Or.inl ⟨min_eq_left h.le,rfl⟩⟩
  · refine ⟨min a b,?_,?_⟩
    · rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field] at hf hg ⊢
      refine (hf.min hg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hh : 0 ≤ x-r := sub_nonneg.mpr (le_of_lt hx.1)
      rw [h,min_self,min_div_div_right hh,min_sub_sub_right]
    rcases le_total a b with hd | hd
    · exact Or.inl ⟨min_eq_left h.le,min_eq_left hd⟩
    · exact Or.inr ⟨min_eq_right h.ge,min_eq_right hd⟩
  · have hh := hg.continuousWithinAt.tendsto.eventually_lt hf.continuousWithinAt.tendsto h
    exact ⟨b,hg.congr_of_eventuallyEq (hh.mono fun _ hx => min_eq_right hx.le)
      (min_eq_right h.le), Or.inr ⟨min_eq_right h.le,rfl⟩⟩

private theorem max_branch {f g : ℝ → ℝ} {a b r : ℝ}
    (hf : HasDerivWithinAt f a (Ioi r) r) (hg : HasDerivWithinAt g b (Ioi r) r) :
    ∃ d, HasDerivWithinAt (fun x => max (f x) (g x)) d (Ioi r) r ∧
      ((max (f r) (g r) = f r ∧ d = a) ∨ (max (f r) (g r) = g r ∧ d = b)) := by
  rcases lt_trichotomy (g r) (f r) with h | h | h
  · have hh := hg.continuousWithinAt.tendsto.eventually_lt hf.continuousWithinAt.tendsto h
    exact ⟨a,hf.congr_of_eventuallyEq (hh.mono fun _ hx => max_eq_left hx.le)
      (max_eq_left h.le), Or.inl ⟨max_eq_left h.le,rfl⟩⟩
  · refine ⟨max a b,?_,?_⟩
    · rw [hasDerivWithinAt_iff_tendsto_slope,slope_fun_def_field] at hf hg ⊢
      refine (hf.max hg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hh : 0 ≤ x-r := sub_nonneg.mpr (le_of_lt hx.1)
      rw [← h,max_self,max_div_div_right hh,max_sub_sub_right]
    rcases le_total b a with hd | hd
    · exact Or.inl ⟨max_eq_left h.le,max_eq_left hd⟩
    · exact Or.inr ⟨max_eq_right h.ge,max_eq_right hd⟩
  · have hh := hf.continuousWithinAt.tendsto.eventually_lt hg.continuousWithinAt.tendsto h
    exact ⟨b,hg.congr_of_eventuallyEq (hh.mono fun _ hx => max_eq_right hx.le)
      (max_eq_right h.le), Or.inr ⟨max_eq_right h.le,rfl⟩⟩

/-- The right derivative of the clipped charge either follows the true
pressure with the same value or is nonnegative. This includes ties. -/
theorem clipped_derivative (e : Exterior) {r : ℝ} (hr : 1 < r) :
    ∃ d, HasDerivWithinAt e.Z d (Ioi r) r ∧
      (0 ≤ d ∨ (e.Z r = e.W r ∧ HasDerivAt e.W d r)) := by
  obtain ⟨u,hu,hu'⟩ := max_branch (hasDerivAt_const r (0:ℝ)).hasDerivWithinAt
    (e.dW hr).hasDerivWithinAt
  obtain ⟨d,hd,hd'⟩ := min_branch (e.dcap hr).hasDerivWithinAt hu
  refine ⟨d,hd,?_⟩
  change (e.Z r = e.cap r ∧ _) ∨ (e.Z r = max 0 (e.W r) ∧ _) at hd'
  rcases hd' with ⟨hw,rfl⟩ | ⟨hw,rfl⟩
  · have hcap : e.cap r ∈ Icc 0 (e.Z r) := hw ▸ ⟨e.Z_nonneg _,le_rfl⟩
    exact Or.inl (div_nonneg (mul_nonneg (e.u_bounds hr.le).1 (e.mass_gain hr hcap))
      (sqrt_nonneg _))
  rcases hu' with ⟨_,h⟩ | ⟨h,h'⟩
  · exact Or.inl h.ge
  exact Or.inr ⟨hw.trans h,h' ▸ e.dW hr⟩

end HawkingRadiation.Exterior
