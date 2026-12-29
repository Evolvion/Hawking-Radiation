import HawkingRadiation.AngularRadial

/-! # Energy cuts independent of the matching radius -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

/-- The equation for the scalar field is used through 2b and that for
the rescaled field thereafter. No sign of the rescaled potential is
required in the matter region. -/
structure Cuts (e : Exterior) (b Λ w L R : ℝ) : Prop where
  near : L ∈ Ioc (1:ℝ) (5/4)
  far : 2*b ≤ R
  at_left : centrifugal e L * Λ = w^2
  at_right : potential e Λ R = w^2
  increasing : ∀ r ∈ Ioc 1 L, ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 ≤ d
  decreasing : ∀ r ∈ Ici R, ∃ d, HasDerivAt (potential e Λ) d r ∧ d ≤ 0
  tail : ∀ r, R ≤ r → 0 ≤ potential e Λ r
  inner : ∀ r ∈ Icc L (2*b), w^2 ≤ centrifugal e r * Λ
  outer : ∀ r ∈ Icc (2*b) R, w^2 ≤ potential e Λ r

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}

namespace Cuts

variable (c : Cuts e b Λ w L R) (z : Scattering e Λ w B)
include c z

/-- The incoming radial momentum is bounded by the horizon energy. -/
theorem incoming (hΛ : 0 ≤ Λ) : z.re.q L^2+z.im.q L^2 ≤ 8*w^2 := by
  have he (X : Mode e Λ w) (r : ℝ) (hr : r ∈ Ioc 1 L) : X.v L^2 ≤ X.left r := by
    have hm : AntitoneOn X.leftE (Ioc 1 L) := by
      apply Transfer.anti_of_deriv (convex_Ioc _ _)
      intro t ht
      obtain ⟨d,hd,h₀⟩ := c.increasing t ht
      have hp := zero_lt_one.trans ht.1
      refine ⟨_,X.dleft ht.1 hd,sub_nonpos.mpr ?_⟩
      exact (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hp.le).trans (by positivity)
    have hh := hm hr (right_mem_Ioc.mpr c.near.1) hr.2
    rw [Mode.leftE,c.at_left,sub_self,zero_mul,add_zero] at hh
    unfold Mode.leftE at hh
    have hp : 0 ≤ centrifugal e r := div_nonneg
      (mul_nonneg (e.A_pos hr.1.le).le (e.speed_bounds hr.1).1.le) (sq_nonneg _)
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (mul_nonneg hp hΛ)) (sq_nonneg _)))
  have ht : z.re.v L^2+z.im.v L^2 ≤ 2*w^2 := by
    refine ge_of_tendsto z.horizon ?_
    filter_upwards [Ioc_mem_nhdsGT c.near.1] with r hr
    exact add_le_add (he z.re r hr) (he z.im r hr)
  have hL := zero_lt_one.trans c.near.1
  have hd : L^4 ≤ 4 := (pow_le_pow_left₀ hL.le c.near.2 4).trans (by norm_num)
  unfold Mode.v at ht
  field_simp at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hd (sq_nonneg w)]

/-- The outgoing radial momentum is bounded by the free energy at infinity. -/
theorem outgoing (hR : 1 < R) : z.re.p R^2 + z.im.p R^2 ≤ B := by
  have he (X : Mode e Λ w) (r : ℝ) (hr : R ≤ r) : X.p R^2 ≤ X.right r := by
    have hm : MonotoneOn X.rightE (Ici R) := by
      apply Transfer.mono_of_deriv (convex_Ici _)
      intro t ht
      obtain ⟨_,hd,h₀⟩ := c.decreasing t ht
      exact ⟨_,X.dright (hR.trans_le ht) hd,
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg _))⟩
    have hh := hm (mem_Ici.mpr le_rfl) hr hr
    rw [Mode.rightE,c.at_right,sub_self,zero_mul,add_zero] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_self _ (c.tail _ hr)) (sq_nonneg _)))
  apply ge_of_tendsto z.infinity
  filter_upwards [eventually_ge_atTop R] with r hr
  exact add_le_add (he z.re r hr) (he z.im r hr)

/-- Conserved flux selects the normalized column at the inner cut. -/
theorem column (hR : 1 < R) (hw : 0 < w) (hΛ : 0 ≤ Λ) :
    ∃ X : Mode e Λ w, X.u L = 1 ∧ X.q L = 0 ∧ X.p R^2 ≤ 8*B := by
  let X := z.re.mix z.im (z.im.q L/w) (-(z.re.q L)/w)
  have hf := z.flux L c.near.1
  unfold Mode.flux at hf
  refine ⟨X,?_,?_,?_⟩
  · simp only [X,Mode.mix]
    field_simp
    linarith only [hf]
  · simp only [X,Mode.mix]
    ring
  · have hB : 0 ≤ B := le_trans (by positivity) z.lower
    have hh := mul_le_mul (c.incoming z hΛ) (c.outgoing z hR) (by positivity) (by positivity)
    have hp : X.p R*w = z.im.q L*z.re.p R - z.re.q L*z.im.p R := by
      unfold X
      rw [Mode.p_mix]
      field_simp
      ring
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
    rw [← mul_pow,hp]
    linarith only [hh,sq_nonneg (z.re.q L*z.re.p R+z.im.q L*z.im.p R)]

end Cuts

end Barrier
end HawkingRadiation.Matched
