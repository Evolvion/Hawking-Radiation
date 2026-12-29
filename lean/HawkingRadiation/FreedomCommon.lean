import HawkingRadiation.FreedomScale

/-! # The common outgoing row in the two normalizations -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {g f : ℝ → ℝ} {a s t k C : ℝ}

def projected (P : Solution g k (Ioi t)) (z : ℂ) := P.mix (-z.im) z.re

theorem projected_u (P : Solution g k (Ioi t)) (z : ℂ) (a : ℝ) :
    (projected P z).u a = wedge z (P.field a) := by
  simp only [projected,Solution.mix,Wave.combine,wedge,Solution.field]
  ring

theorem projected_v (P : Solution g k (Ioi t)) (z : ℂ) (a : ℝ) :
    (projected P z).v a = wedge z (P.velocity a) := by
  simp only [projected,Solution.mix,Wave.combine,wedge,Solution.velocity]
  ring

variable {P : Solution g k (Ioi t)} {Q : Solution f (k*C) (Ioi s)}

theorem projected_start (ho : Outgoing P) (ht : 0 < t) (ha : t < a) :
    (projected P (P.F a)).u a = k ∧ (projected P (P.F a)).v a = 0 ∧
    (projected P (P.B a)).u a = 0 ∧ (projected P (P.B a)).v a = k := by
  have he := ho.area ht.le ha
  unfold wedge at he
  simp only [projected_u,projected_v,wedge,Solution.F,Solution.B,Complex.neg_re,Complex.neg_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination k*he
  · ring
  · ring
  · linear_combination k*he

theorem projected_limit (ho : Outgoing P) (z : ℂ) :
    Tendsto (projected P z).freeEnergy atTop (𝓝 (Complex.normSq z)) := by
  have he := ho.mix_tendsto (-z.im) z.re
  rwa [neg_sq,add_comm,show z.re^2+z.im^2 = Complex.normSq z by rw [Complex.normSq_apply]; ring] at he

theorem Scale.common (h : Scale g f t s a C) (ho : Outgoing P) (hi : Outgoing Q)
    {z y : ℂ} (hu : (projected P z).u a = (projected Q y).u (a/C)/C)
    (hv : (projected P z).v a = (projected Q y).v (a/C)/C) :
    Complex.normSq z = Complex.normSq y := by
  have ht : Tendsto (fun x : ℝ => x/C) atTop atTop :=
    tendsto_id.atTop_div_const h.factor
  refine tendsto_nhds_unique (projected_limit ho z) (((projected_limit hi y).comp ht).congr' ?_)
  filter_upwards [eventually_ge_atTop a] with x hx
  exact (h.reduced_eq _ _ hu hv hx).symm

theorem Scale.same_row (h : Scale g f t s a C) (ho : Outgoing P) (hi : Outgoing Q) :
    totalRow P a = totalRow Q (a/C) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := projected_start ho h.left h.lo
  obtain ⟨h₁',h₂',h₃',h₄'⟩ := projected_start hi h.right h.hi
  have hc := h.factor
  unfold totalRow
  exact congrArg₂ (·+·)
    (h.common ho hi (by rw [h₁,h₁',mul_div_cancel_right₀ _ hc.ne']) (by rw [h₂,h₂',zero_div]))
    (h.common ho hi (by rw [h₃,h₃',zero_div]) (by rw [h₄,h₄',mul_div_cancel_right₀ _ hc.ne']))

end HawkingRadiation.Freedom
