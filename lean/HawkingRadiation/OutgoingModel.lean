import HawkingRadiation.OutgoingWindow

/-! # Linear growth of the model wall on the expanding band -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall.Window
open HawkingRadiation.Uniform Density Transfer


variable {e : Exterior} {t a ρ k m : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}

private theorem estimate_cost (h : ReferenceWave.Outer.Cut w a) (ha : k*a ≤ 1) :
    |Schwarzschild.costIntegral w a| ≤ 9*k := by
  have hp := h.pos
  have hk := h.positive
  have hm := h.mass
  have hl : a ≤ 1/k := (le_div_iff₀ hk).mpr (by linarith)
  have he := h.tail hl
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr
    (h.weight_int.mono_set Ioc_subset_Ioi_self)
  have hh : ∫ x in a..1/k, Schwarzschild.weight w x ≤ ∫ _x in a..1/k, 6*k^2 := by
    refine intervalIntegral.integral_mono_on hl hi intervalIntegrable_const ?_
    intro x hx
    have hu := hp.trans_le hx.1
    have hv : 0 ≤ 1 - w.u x ^ 2 := by
      linarith [h.wall.field_le_one (Schwarzschild.speed hm) h.inside hx.1,sq_nonneg (w.v x)]
    rw [Schwarzschild.weight,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (sub_le_self 3
      (by positivity : 0 ≤ 4*m/x)) hv).trans ?_
    linarith [(abs_le.mp (h.field hx.1)).1,sq_nonneg (w.u x-1)]
  rw [← intervalIntegral.integral_Ioi_sub_Ioi h.weight_int hl,
    intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [show (1/k-a)*(6*k^2) = 6*k-6*a*k^2 by field_simp] at hh
  rw [show 3/(1/k) = 3*k by field_simp] at he
  rw [abs_of_nonneg (Schwarzschild.costIntegral_mem h.wall h.mass h.inside
    (by linarith [h.gap]) hk).1, Schwarzschild.costIntegral]
  linarith only [hh,(abs_le.mp he).2, show 0 ≤ a*k^2 by positivity]

theorem model_bound (h : Window e t ρ) (hk : 0 < k) (ha : k*(t*ρ) ≤ 1) :
    |model e t ρ k - 1| ≤ 20 * (t*ρ) * k := by
  have hc := model_mass h.positive h.cut h.mass
  obtain ⟨sol⟩ := hc.wall k hk
  have g : ReferenceWave.Outer.Cut sol.w (t*ρ) := ⟨hk,hc.mass,hc.inside,hc.gap,sol.reflecting⟩
  have hp := sol.outgoing.N_pos g.mass g.positive g.inside
  have hu := Schwarzschild.density_le_two g.wall sol.outgoing g.mass g.inside g.gap hk
  have he := Schwarzschild.inverse_density sol.w g.wall sol.outgoing g.mass hk g.inside
    (by linarith [g.mass,g.gap])
  have ht := h.positive
  have hρ := h.pos
  have hm := g.mass
  rw [← sol.density,show sol.ψ.N (t*ρ)-1 = -sol.ψ.N (t*ρ)*((sol.ψ.N (t*ρ))⁻¹-1)
    by field_simp; ring, abs_mul,abs_neg,abs_of_pos hp, he,
    show ∀ x y : ℝ, 1+x-y-1=x-y by intros; ring]
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  have hh := abs_sub ((k*(t*ρ))^2) (t*e.Mg ρ*Schwarzschild.costIntegral sol.w (t*ρ))
  rw [abs_of_nonneg (sq_nonneg (k*(t*ρ))),abs_mul,abs_of_nonneg hm] at hh
  have hf := estimate_cost g ha
  unfold Schwarzschild.costIntegral at hf hh
  linarith only [hh,mul_le_mul_of_nonneg_left hf hm,
    mul_le_mul_of_nonneg_right g.inside.le hk.le,
    mul_le_mul_of_nonneg_left ha (show 0 ≤ k*(t*ρ) by positivity)]

end HawkingRadiation.FixedWall.Window
