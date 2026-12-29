import HawkingRadiation.ReferenceWaveOuterIntegral

/-! # The uniform logarithmic cost of the exterior wall

Inverting the energy and performing the Planck average cost only a
quadratic error, with a universal constant. The cut a and the mass
parameter m in this file are measured in thermal units.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer

def Moments (g : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, IntegrableOn (fun k => k^n*g k) (Ioi 0)

def Tame (f : ℝ → ℝ) : Prop :=
  ∀ g, Moments g → Moments (fun k => f k * g k)

namespace Tame

variable {f g : ℝ → ℝ}

theorem integrable (h : Tame f) : IntegrableOn (fun k => f k * weight k) (Ioi 0) := by
  simpa only [pow_zero,one_mul] using h weight weight_moment 0

theorem const (a : ℝ) : Tame (fun _ => a) := by
  intro g hg n
  exact ((hg n).const_mul a).congr (.of_forall fun _ => by ring)

theorem var : Tame (fun k => k) := by
  intro g hg n
  exact (hg (n+1)).congr (.of_forall fun _ => by ring)

theorem mul (hf : Tame f) (hg : Tame g) : Tame (fun k => f k * g k) := by
  intro u hu
  simp only [mul_assoc]
  exact hf _ (hg _ hu)

theorem add (hf : Tame f) (hg : Tame g) : Tame (fun k => f k + g k) := by
  intro u hu n
  exact ((hf _ hu n).add (hg _ hu n)).congr (.of_forall fun _ => by simp only [Pi.add_apply]; ring)

theorem div (hf : Tame f) (c : ℝ) : Tame (fun k => f k / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

theorem pow (hf : Tame f) (n : ℕ) : Tame (fun k => f k ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

end Tame

namespace Outer

variable {k m a : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}
  {P : Solution (schwarzschild m) k (Ioi m)}

def first (k : ℝ) := k^2 + (16*k^2+3)*(π/2)
def second (k : ℝ) := k^2 + error k + 2*(first k)^2
def integratedError := ∫ k in Ioi 0, second k * weight k

theorem tame : Tame second := by
  change Tame (fun k => k^2 + error k + 2*(first k)^2)
  unfold first error bounded force
  repeat' first | exact Tame.const _ | exact Tame.var | apply Tame.pow |
    apply Tame.mul | apply Tame.add

theorem Cut.linear (h : Cut w a) (ho : Outgoing P) (ha : a ≤ 1) :
    |(P.N a)⁻¹ - 1| ≤ a * first k := by
  have hp := h.pos
  have hc := Schwarzschild.costIntegral_mem h.wall h.mass h.inside
    (by linarith [h.gap,h.mass]) h.positive
  rw [Schwarzschild.inverse_density w h.wall ho h.mass h.positive h.inside
    (by linarith [h.gap,h.mass])]
  have hh := mul_le_mul h.inside.le hc.2 hc.1 hp.le
  have hu := mul_nonneg h.mass hc.1
  have hv := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le ha) (sq_nonneg k)
  unfold Schwarzschild.costIntegral at hh hu
  unfold first
  rw [abs_le]
  constructor <;> linarith only [hh,hu,hv,sq_nonneg (k*a)]

theorem Cut.quadratic (h : Cut w a) (ho : Outgoing P) (ha : a ≤ 1) :
    |P.N a - 1 - π*k*m - 11/3*k^2*m^2*log (1/a)| ≤ a^2 * second k := by
  have hn := ho.N_pos h.mass h.positive h.inside
  have hu := Schwarzschild.density_le_two h.wall ho h.mass h.inside h.gap h.positive
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h.linear ho ha) 2
  rw [sq_abs] at hs
  have hh := mul_le_mul hu hs (sq_nonneg _) (by norm_num)
  have he : P.N a*((P.N a)⁻¹-1)^2 = (P.N a-1)+((P.N a)⁻¹-1) := by field_simp; ring
  have hp := mul_nonneg hn.le (sq_nonneg ((P.N a)⁻¹ - 1))
  rw [he] at hh hp
  have hr := h.reciprocal ho ha
  rw [second,abs_le]
  constructor <;> linarith only [hh,hp,(abs_le.mp hr).1,(abs_le.mp hr).2,sq_nonneg (a*first k)]

theorem integrated {N : ℝ → ℝ} (hN : FinitePower N) (hm : 0 ≤ m) (hg : 6*m ≤ a)
    (hi : m < a) (ha : a ≤ 1)
    (hw : ∀ k, 0 < k → Nonempty (WallSolution m a k (N k))) :
    |luminosity N - 1 - Support.seriesMoment*m -
      11/3*Spectrum.meanSquare*m^2*log (1/a)| ≤ a^2 * integratedError := by
  have h₁ : IntegrableOn (fun k => k*weight k) (Ioi 0) := by simpa using weight_moment 1
  let F (k : ℝ) := N k*weight k - weight k - (π*m)*(k*weight k)
    - (11/3*m^2*log (1/a))*(k^2*weight k)
  have he : (∫ k in Ioi 0, F k) = luminosity N - 1 - Support.seriesMoment*m -
      11/3*Spectrum.meanSquare*m^2*log (1/a) := by
    unfold F
    erw [integral_sub ((Integrable.sub hN weight_integrable).sub (h₁.const_mul _))
      ((weight_moment 2).const_mul _),
      integral_sub (Integrable.sub hN weight_integrable) (h₁.const_mul _),
      integral_sub hN weight_integrable,integral_const_mul,integral_const_mul,
      weight_unit,weight_first,weight_second,luminosity_integral,moment_eq]
    ring
  rw [← he,← Real.norm_eq_abs,integratedError,← integral_const_mul]
  apply norm_integral_le_of_norm_le (tame.integrable.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  obtain ⟨s⟩ := hw k hk
  have h : Cut s.w a := ⟨hk,hm,hi,hg,s.reflecting⟩
  have hu := h.quadratic s.outgoing ha
  rw [s.density] at hu
  rw [show F k = (N k-1-π*k*m-11/3*k^2*m^2*log (1/a))*weight k by unfold F; ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (weight_pos hk).le

end Outer
end HawkingRadiation.ReferenceWave
