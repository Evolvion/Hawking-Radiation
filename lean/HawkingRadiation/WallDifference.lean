import HawkingRadiation.WallVariation

/-! # Cancellation of the quadratic wall term at nearby masses

The two walls need not have an individually known finite coefficient.
Their difference, after the explicit linear mass shift, is small to
quadratic order as soon as the difference in physical masses times
log(1/t) tends to zero.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

variable {a k m n : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}
  {v : Wave (schwarzschild n) k (Ioi n)}
  {P : Solution (schwarzschild m) k (Ioi m)}
  {Q : Solution (schwarzschild n) k (Ioi n)}

def variation (k : ℝ) := 4*(error k+316*k^2)+6*π*k*first k

theorem variation_tame : Tame variation := by
  change Tame (fun k => 4*(error k+316*k^2)+6*π*k*first k)
  unfold first error bounded force
  repeat' first | exact Tame.const _ | exact Tame.var | apply Tame.pow |
    apply Tame.mul | apply Tame.add

namespace Cut

variable (h : Cut w a) (g : Cut v a)
include h

theorem cost_error (ha : a ≤ 1) :
    |Schwarzschild.costIntegral w a-π*k| ≤ a*error k + 4*k^2*a*log (1/a) := by
  have hh := h.cost_integral ha
  have hl := log_nonneg ((one_le_div h.pos).mpr ha)
  have hn := h.mass
  unfold drift at hh
  have hu := mul_le_mul_of_nonneg_right (show 11/3*k^2*m ≤ 4*k^2*a by
    linarith only [mul_le_mul_of_nonneg_left h.inside.le (sq_nonneg k),
      mul_nonneg (sq_nonneg k) h.pos.le]) hl
  have hv : 0 ≤ 11/3*k^2*m*log (1/a) := by positivity
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,hu,hv]

theorem density_error (ho : Outgoing P) (ha : a ≤ 1) :
    |P.N a-1| ≤ 2*(a*first k) := by
  have hp := ho.N_pos h.mass h.positive h.inside
  have hu := Schwarzschild.density_le_two h.wall ho h.mass h.inside h.gap h.positive
  rw [show P.N a-1 = -P.N a*((P.N a)⁻¹-1) by field_simp; ring,
    abs_mul,abs_neg,abs_of_pos hp]
  exact mul_le_mul hu (h.linear ho ha) (abs_nonneg _) (by norm_num)

include g

theorem inverse_difference (ho : Outgoing P) (hu : Outgoing Q) (ha : a ≤ 1) :
    |(Q.N a)⁻¹-(P.N a)⁻¹-π*k*(m-n)| ≤
      a*|m-n| *(1+log (1/a))*(error k+316*k^2) + 6*a^3 := by
  have hk := h.positive
  have hp := h.pos
  have hn := g.mass
  have hl := log_nonneg ((one_le_div h.pos).mpr ha)
  have he : 0 ≤ error k := by unfold error bounded force; positivity
  have hi : (Q.N a)⁻¹-(P.N a)⁻¹-π*k*(m-n) =
      (m-n)*(Schwarzschild.costIntegral w a-π*k) +
      n*(Schwarzschild.costIntegral w a-Schwarzschild.costIntegral v a) := by
    rw [Schwarzschild.inverse_density w h.wall ho h.mass hk h.inside (by linarith [h.mass,h.gap]),
      Schwarzschild.inverse_density v g.wall hu hn hk g.inside (by linarith [g.gap])]
    unfold Schwarzschild.costIntegral
    ring
  rw [hi]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hn]
  have h₁ := mul_le_mul_of_nonneg_left (h.cost_error ha) (abs_nonneg (m-n))
  have h₂ := mul_le_mul g.inside.le (h.cost_difference g ha) (abs_nonneg _) hp.le
  linarith only [h₁,h₂,show 0 ≤ a*|m-n| *log (1/a)*error k by positivity,
    show 0 ≤ a*|m-n| *k^2 by positivity]

theorem density_difference (ho : Outgoing P) (hu : Outgoing Q) (ha : a ≤ 1) :
    |P.N a-Q.N a-π*k*(m-n)| ≤ a*|m-n| *(1+log (1/a))*variation k + 24*a^3 := by
  have hp := ho.N_pos h.mass h.positive h.inside
  have hq := hu.N_pos g.mass g.positive g.inside
  have hp' := Schwarzschild.density_le_two h.wall ho h.mass h.inside h.gap h.positive
  have hq' := Schwarzschild.density_le_two g.wall hu g.mass g.inside g.gap g.positive
  have hk := h.positive
  have hx := h.pos
  have hl := log_nonneg ((one_le_div h.pos).mpr ha)
  have hf : 0 ≤ first k := by unfold first; positivity
  have h₁ : |P.N a*Q.N a-1| ≤ 6*(a*first k) := by
    rw [show P.N a*Q.N a-1 = (P.N a-1)*Q.N a + (Q.N a-1) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos hq]
    linarith only [mul_le_mul (h.density_error ho ha) hq' hq.le
      (by positivity),g.density_error hu ha]
  have h₂ : P.N a*Q.N a ≤ 4 := (mul_le_mul hp' hq' hq.le (by norm_num)).trans_eq (by norm_num)
  rw [show P.N a-Q.N a-π*k*(m-n) =
    (P.N a*Q.N a)*((Q.N a)⁻¹-(P.N a)⁻¹-π*k*(m-n)) + (P.N a*Q.N a-1)*(π*k*(m-n)) by
      field_simp
      ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (mul_pos hp hq),abs_mul,abs_mul,abs_of_pos (mul_pos pi_pos hk)]
  have h₃ := mul_le_mul h₂ (h.inverse_difference g ho hu ha) (abs_nonneg _) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ π*k*|m-n|)
  unfold variation
  linarith only [h₃,h₄,show 0 ≤ a*|m-n| *log (1/a)*π*k*first k by positivity]

end Cut

def integratedVariation := ∫ k in Ioi 0, variation k * weight k

structure AtMass (N : ℝ → ℝ) (m a : ℝ) : Prop where
  finite : FinitePower N
  mass : 0 ≤ m
  inside : m < a
  gap : 6*m ≤ a
  wall : ∀ k, 0 < k → Nonempty (WallSolution m a k (N k))

variable {N S : ℝ → ℝ}

theorem AtMass.difference (h : AtMass N m a) (g : AtMass S n a) (ha : a ≤ 1) :
    |luminosity N-luminosity S-Support.seriesMoment*(m-n)| ≤
      a*|m-n| *(1+log (1/a))*integratedVariation + 24*a^3 := by
  have hi : IntegrableOn (fun k => k*weight k) (Ioi 0) := by simpa using weight_moment 1
  let F (k : ℝ) := N k*weight k - S k*weight k - (π*(m-n))*(k*weight k)
  have he : (∫ k in Ioi 0, F k) = luminosity N - luminosity S - Support.seriesMoment*(m-n) := by
    unfold F
    erw [integral_sub (Integrable.sub h.finite g.finite) (hi.const_mul _),
      integral_sub h.finite g.finite,integral_const_mul,
      weight_first,luminosity_integral,luminosity_integral,moment_eq]
    ring
  let C := a*|m-n| *(1+log (1/a))
  let T (k : ℝ) := C*(variation k * weight k) + 24*a^3*weight k
  have hb : (∫ k in Ioi 0, T k) = C*integratedVariation + 24*a^3 := by
    unfold T
    erw [integral_add (variation_tame.integrable.const_mul C) (weight_integrable.const_mul _),
      integral_const_mul,integral_const_mul,weight_unit,mul_one]
    rfl
  change _ ≤ C*integratedVariation+24*a^3
  rw [← he,← Real.norm_eq_abs,← hb]
  apply norm_integral_le_of_norm_le ((variation_tame.integrable.const_mul C).add
    (weight_integrable.const_mul (24*a^3)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  obtain ⟨u⟩ := h.wall k hk
  obtain ⟨v⟩ := g.wall k hk
  have h₁ : Cut u.w a := ⟨hk,h.mass,h.inside,h.gap,u.reflecting⟩
  have h₂ : Cut v.w a := ⟨hk,g.mass,g.inside,g.gap,v.reflecting⟩
  have hh := h₁.density_difference h₂ u.outgoing v.outgoing ha
  rw [u.density,v.density] at hh
  rw [show F k = (N k-S k-π*k*(m-n))*weight k by unfold F; ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk)]
  exact (mul_le_mul_of_nonneg_right hh (weight_pos hk).le).trans_eq (by rw [Pi.add_apply]; unfold C; ring)

end HawkingRadiation.ReferenceWave.Outer
