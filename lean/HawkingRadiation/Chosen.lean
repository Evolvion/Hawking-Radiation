import HawkingRadiation.Thermal

/-! # Extraction on the scale of the mass seen at the cut

The mass scale is allowed to drift. In units T = t M the comparison wall
has unit mass. Both error terms vanish on this scale before one knows any
upper bound on M.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Transfer

/-- Pointwise thermal flatness suffices. No convergence is required
at a moving radius or on an interval extending down to zero. -/
structure ThermalSequence (e : ℕ → Exterior) (t : ℕ → ℝ) (D : ℕ → ℝ → ℝ) : Prop where
  radiation : ∀ n, Radiation (e n) (t n) (D n)
  cold : Tendsto t atTop (𝓝 0)
  flat : ∀ r, 0 < r → Tendsto (fun n => thermal (e n) (t n) r) atTop (𝓝 1)

structure Chosen (e : ℕ → Exterior) (t B ρ : ℕ → ℝ) (D N Ns : ℕ → ℝ → ℝ) : Prop where
  family : ThermalSequence e t D
  large : Tendsto B atTop atTop
  cut : ∀ n, Cut (e n) (t n) (B n) (ρ n)
  data : ∀ n, CutData (e n) (t n) (B n) (ρ n) (D n) (N n) (Ns n)

variable {e : ℕ → Exterior} {t B ρ : ℕ → ℝ} {D N Ns : ℕ → ℝ → ℝ}

theorem ThermalSequence.subseq (s : ThermalSequence e t D)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ThermalSequence (e ∘ φ) (t ∘ φ) (D ∘ φ) :=
  ⟨fun n => s.radiation (φ n),s.cold.comp hφ,fun _ hr => (s.flat _ hr).comp hφ⟩

theorem ThermalSequence.select (s : ThermalSequence e t D) :
    ∃ (φ : ℕ → ℕ) (B ρ : ℕ → ℝ) (N Ns : ℕ → ℝ → ℝ),
      StrictMono φ ∧ Chosen (e ∘ φ) (t ∘ φ) B ρ (D ∘ φ) N Ns := by
  let B (n : ℕ) := (n : ℝ) + 12
  have hb (n : ℕ) : 12 ≤ B n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have he (n : ℕ) : ∀ᶠ j in atTop, ∃ r, Cut (e j) (t j) (B n) r := by
    have hp : 0 < B n := by linarith [hb n]
    have h₁ := (s.cold.mul_const (B n ^ 3)).eventually_lt_const
      (by simp : (0:ℝ) * B n ^ 3 < 1)
    have h₂ := ((tendsto_const_nhds.sub (s.flat _ hp)).const_mul (B n)).eventually_lt_const
      (show B n * (1 - 1) < 1/B n by simp [hp])
    filter_upwards [h₁,h₂] with j hj hj'
    exact select_cut (s.radiation j).positive (hb n) hj.le hj'.le
  obtain ⟨φ,hφ,hp⟩ := extraction_forall_of_eventually he
  choose ρ hρ using hp
  choose N Ns hN using fun n => (s.radiation (φ n)).cuts _ _ (hρ n)
  exact ⟨φ,B,ρ,N,Ns,hφ,s.subseq hφ.tendsto_atTop,
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop,hρ,hN⟩

namespace Chosen
variable (c : Chosen e t B ρ D N Ns)

include c

theorem subseq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Chosen (e ∘ φ) (t ∘ φ) (B ∘ φ) (ρ ∘ φ) (D ∘ φ) (N ∘ φ) (Ns ∘ φ) :=
  ⟨c.family.subseq hφ,c.large.comp hφ,fun n => c.cut (φ n),fun n => c.data (φ n)⟩

theorem waves : Waves e t ρ D N :=
  ⟨fun n => (c.data n).waves, fun n => (c.family.radiation n).sphere, fun n => (c.data n).wall⟩

theorem radius : Tendsto (fun n => t n*ρ n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (c.large.const_div_atTop 6)
    (fun n => (c.cut n).radius.le) (fun n => (c.cut n).small)

theorem ratio :
    Tendsto (fun n => (t n*ρ n)^2/(t n*(e n).Mg (ρ n))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (c.large.const_div_atTop 36)
    (fun n => div_nonneg (sq_nonneg _) (c.cut n).pos.le) (fun n => (c.cut n).ratio)

theorem far :
    Tendsto (fun n => (t n*ρ n)/((t n*(e n).Mg (ρ n))*B n^4)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (c.large.const_div_atTop 6)
    (fun n => div_nonneg (c.cut n).radius.le
      (mul_nonneg (c.cut n).pos.le (by positivity))) (fun n => (c.cut n).far)

theorem rescaled :
    Wall (fun n => t n*(e n).Mg (ρ n)) (fun n => t n*ρ n) (fun _ => 1) Ns 1 := by
  refine ⟨fun n => (c.cut n).pos,fun _ => zero_lt_one,?_,c.radius,c.ratio,
    tendsto_const_nhds,?_,fun n => (c.data n).measurable⟩
  · intro n
    simpa using (c.cut n).gap
  · intro n k hk
    simpa using (c.data n).solutions k hk

theorem order (n : ℕ) : luminosity (Ns n) ≤ luminosity (N n) :=
  (c.data n).order (c.cut n) (c.rescaled.integrable n)

end Chosen
end HawkingRadiation
