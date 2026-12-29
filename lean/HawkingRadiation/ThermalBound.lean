import HawkingRadiation.MassScale
import HawkingRadiation.ColdBound

/-! # The first-order bound for thermally flat cold sequences

A putative violation bounds the slope on a subsequence. This supplies
both the visible mass bound and the optical matching scale. In
particular, the sequence need not have limits of horizon or ADM data.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

variable {e : ℕ → Exterior} {t B ρ : ℕ → ℝ} {D N Ns : ℕ → ℝ → ℝ} {μ K : ℝ}

theorem Chosen.outer (c : Chosen e t B ρ D N Ns)
    (hm : Tendsto (fun n => (e n).Mg (ρ n)) atTop (𝓝 μ)) :
    Outer e t ρ D N Ns μ := by
  have hs : Tendsto (fun n => (t n*ρ n)^2/t n) atTop (𝓝 0) := by
    have hu := c.ratio.mul hm
    rw [zero_mul] at hu
    apply hu.congr'
    filter_upwards with n
    have hp := zero_lt_one.trans_le (c.cut n).mass
    rw [← div_div, div_mul_cancel₀ _ hp.ne']
  have hr : Tendsto (fun n => (t n*ρ n)/(t n*B n^4)) atTop (𝓝 0) := by
    have hu := c.far.mul hm
    rw [zero_mul] at hu
    apply hu.congr'
    filter_upwards with n
    have hp := zero_lt_one.trans_le (c.cut n).mass
    rw [mul_right_comm (t n), ← div_div, div_mul_cancel₀ _ hp.ne']
  have hp (n : ℕ) := (c.cut n).scale
  have hf (n : ℕ) := (c.cut n).speed
  have hb (n : ℕ) := (c.cut n).unit
  refine ⟨fun n => (c.family.radiation n).scale, c.family.cold,
    tendsto_atTop_mono (fun n => (c.cut n).outside) c.large,
    fun n => (c.cut n).out,c.family.flat,⟨5/6,by norm_num,?_⟩,c.waves,?_,
    Eventually.of_forall c.order,?_⟩
  · filter_upwards with n r hr'
    exact hf n r ⟨hr'.1,hr'.2.trans (hb n)⟩
  · exact ⟨hp,fun n => zero_lt_one.trans_le (c.cut n).mass,fun n => (c.cut n).gap,
      c.radius,hs,hm,fun n => (c.data n).solutions,fun n => (c.data n).measurable⟩
  · exact Transfer.negligible (fun n => thermal_speed _ (hp n)) hp
      (fun n => (c.cut n).above) (Eventually.of_forall hb) (by norm_num : (0:ℝ) < 5/6)
      (by norm_num) (Eventually.of_forall hf) hs hr c.waves.data
      (fun n => (increment_integrable (c.waves.sphere n) (c.waves.wall n) _).aestronglyMeasurable)
      (Eventually.of_forall fun n => (c.data n).diag)

namespace ThermalSequence
variable (s : ThermalSequence e t D)
include s

theorem extract (h : ∀ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ K) :
    ∃ (φ : ℕ → ℕ) (ρ : ℕ → ℝ) (N Ns : ℕ → ℝ → ℝ) (μ : ℝ),
      StrictMono φ ∧ Outer (e ∘ φ) (t ∘ φ) ρ (D ∘ φ) N Ns μ := by
  obtain ⟨φ,B,ρ,N,Ns,hφ,c⟩ := s.select
  obtain ⟨μ,ψ,hψ,hm⟩ := c.mass_limit (K := K) (hφ.tendsto_atTop.eventually h)
  exact ⟨φ ∘ ψ,ρ ∘ ψ,N ∘ ψ,Ns ∘ ψ,μ,hφ.comp hψ,(c.subseq hψ.tendsto_atTop).outer hm⟩

theorem first_order : Lower (slope e (luminosity ∘ D)) sigmaStar := by
  intro x hx
  by_contra hn
  have hf : ∃ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ x := fun h =>
    hn (h.mono fun _ h' => lt_of_not_ge h')
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ,ρ,N,Ns,μ,_,o⟩ := (s.subseq hφ.tendsto_atTop).extract (K := x)
    (Eventually.of_forall hp)
  obtain ⟨n,hn⟩ := (o.first_order x hx).exists
  exact hn.not_ge (hp (ψ n))

theorem total_lower {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n) :
    Lower (slope e P) sigmaStar := by
  apply s.first_order.mono
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem spherical_limit {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n)
    (he : Tendsto (slope e P) atTop (𝓝 sigmaStar)) :
    Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar) := by
  apply s.first_order.squeeze he
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem equality (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    ∃ (φ : ℕ → ℕ) (d ρ : ℕ → ℝ) (R N Ns : ℕ → ℝ → ℝ),
      StrictMono φ ∧ Comparison (e ∘ φ) (t ∘ φ) d ρ R (D ∘ φ) N Ns AStar muStar := by
  obtain ⟨φ,ρ,N,Ns,μ,hφ,o⟩ := s.extract
    ((he.eventually_lt_const (show sigmaStar < sigmaStar+1 by linarith)).mono fun _ h => h.le)
  obtain ⟨_,ψ,d,R,hψ,c⟩ := o.mass_and_lapse (he.comp hφ.tendsto_atTop)
  exact ⟨φ ∘ ψ,d,ρ ∘ ψ,R,N ∘ ψ,Ns ∘ ψ,hφ.comp hψ,c⟩

end ThermalSequence
end HawkingRadiation
