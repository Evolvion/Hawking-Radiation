import HawkingRadiation.LayerField

/-! # Smooth charge paths with nondecreasing outward radius

The regularization only needs the sign of the radial velocity before
opening the layer. Allowing equality here also covers a layer whose
entire radial width goes to zero.
-/

open Set Real
open scoped ContDiff
noncomputable section

namespace HawkingRadiation.Layer

open Support

/-- A family of curves in charge coordinates, indexed by a parameter
with a specified admissible set. -/
class Paths (ι : Type) where
  domain : Set ι
  profile : ι → ℝ → ℝ
  tangent : ι → ℝ → ℝ
  range : ∀ {l : ι} {c : ℝ}, l ∈ domain → c ∈ Icc (0:ℝ) (1/4) →
    profile l c ∈ Ioo (23/10:ℝ) (29/10)
  smooth : ∀ {l : ι}, l ∈ domain → ContDiffOn ℝ ∞ (profile l) (Icc (0:ℝ) (1/4))
  derivative : ∀ {l : ι} {c : ℝ}, l ∈ domain → c ∈ Icc (0:ℝ) (1/4) →
    HasDerivWithinAt (profile l) (tangent l c) (Icc (0:ℝ) (1/4)) c
  orientation : ∀ {l : ι} {c : ℝ}, l ∈ domain → c ∈ Icc (0:ℝ) (1/4) →
    tangent l c + profile l c * N (profile l c) c / D (profile l c) c ≤ 0

/-- The nondegenerate paths from the supporting inequality. -/
instance stationaryPaths : Paths ℝ where
  domain := Icc (59/100 : ℝ) (63/100)
  profile := X
  tangent := Xc
  range := X_mem
  smooth := by
    intro l hl
    have hh := contDiffOn_X.comp (contDiffOn_const.prodMk contDiffOn_id)
      (show MapsTo (fun c => (l,c)) (Icc (0:ℝ) (1/4)) params from fun _ hc => ⟨hl,hc⟩)
    exact hh
  derivative := hasDerivWithinAt_X
  orientation := by
    intro l c hl hc
    have hx : 0 < X l c := by linarith [(X_mem hl hc).1]
    have h := mul_neg_of_pos_of_neg hx (rate_neg hl hc)
    rw [rate,mul_add,mul_div_cancel₀ _ hx.ne',← mul_div_assoc] at h
    exact h.le

@[simp] theorem stationary_profile (l : ℝ) : Paths.profile l = X l := rfl
@[simp] theorem stationary_tangent (l : ℝ) : Paths.tangent l = Xc l := rfl

end HawkingRadiation.Layer
