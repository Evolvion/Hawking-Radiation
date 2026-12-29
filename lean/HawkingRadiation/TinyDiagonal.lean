import HawkingRadiation.TinyHeat
import HawkingRadiation.LeadingLeft
import HawkingRadiation.LeadingSample

/-! Canonical positive heat samples and their Laplace transforms.
The bound at each fixed radius holds for the whole time half-line u ≥ L.
There is no uniform luminosity assumption. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer HawkingRadiation.Uniform.Weyl

namespace Uniform.Weyl.SpectrumData

variable {g N : ℝ → ℝ} {a b t : ℝ} (h : SpectrumData g t a N)

def field (b k : ℝ) : ℝ := ((h.reflect_wave k).choose).u b

theorem reflectingAt (b : ℝ) : ReflectingAt g t a b (h.field b) :=
  fun k _ => ⟨_,(h.reflect_wave k).choose_spec,rfl⟩

@[simp] theorem field_start (k : ℝ) : h.field a k = 1 :=
  (h.reflect_wave k).choose_spec.1

def sampleHeat (b : ℝ) : ℝ → ℝ :=
  Heat.diagonal (fun k => N k * h.field b k ^ 2)

def sampleResolvent (b : ℝ) : ℝ → ℝ := Heat.laplace (h.sampleHeat b)

@[simp] theorem sample_start : h.sampleHeat a = Heat.diagonal N := by
  simp [sampleHeat]

theorem sample_true : Leading.TrueDiagonal a (optical g) h.sampleResolvent := by
  intro r hr x hx
  obtain ⟨u,q,hd,hu,he⟩ := h.diagonal_repr hr (h.reflectingAt r) hx
  refine ⟨u,q,hd,?_,he⟩
  rw [sampleResolvent,h.sample_start,hu]

theorem sample_positive (b u : ℝ) : 0 ≤ h.sampleHeat b u := by
  refine mul_nonneg (by positivity : 0 ≤ 2/π)
    (setIntegral_nonneg measurableSet_Ioi ?_)
  intro k hk
  exact mul_nonneg (mul_nonneg (mul_nonneg (h.pos hk).le (sq_nonneg _))
    (sq_nonneg _)) (exp_pos _).le

theorem sample_continuous (hb : a ≤ b) : ContinuousOn (h.sampleHeat b) (Ioi 0) :=
  Heat.diagonal_continuous (h.sample_finite hb (h.reflectingAt b))

theorem sample_majorant (hb : a ≤ b) {u : ℝ} (hu : 0 < u) :
    h.sampleHeat b u ≤ Heat.diagonal N u := by
  have hf := h.reflectingAt b
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (Heat.gaussian_integrable (h.sample_finite hb hf) hu)
    (Heat.gaussian_integrable h.finite hu) measurableSet_Ioi ?_) (by positivity)
  intro k hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (h.sample_le hb hf hk) (sq_nonneg _)) (exp_pos _).le

theorem sample_transform (hb : a ≤ b) :
    Heat.Transform (h.sampleResolvent b) (h.sampleHeat b) := by
  refine ⟨fun u _ => h.sample_positive b u,?_,fun _ _ => rfl⟩
  intro x hx
  have hi := h.represents.transformable
    (fun _ hr => inv_pos.mpr (h.speed.pos (h.start.trans hr))) x hx
  have hc : ContinuousOn (fun u => exp (-(x*u))*h.sampleHeat b u) (Ioi 0) :=
    (show Continuous (fun u => exp (-(x*u))) by fun_prop).continuousOn.mul
      (h.sample_continuous hb)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (h.sample_positive b u))]
  exact mul_le_mul_of_nonneg_left (h.sample_majorant hb hu) (exp_pos _).le

include h in
theorem optical_continuous : ContinuousOn (optical g) (Ici a) := by
  intro r hr
  have hp := h.start.trans_le hr
  exact ((h.speed.diff hp).continuousAt.inv₀ (h.speed.pos hp).ne').continuousWithinAt

include h in
theorem optical_ge (r : ℝ) (hr : r ∈ Ici a) : 1 ≤ optical g r := by
  have hp := h.start.trans_le hr
  exact (one_le_inv₀ (h.speed.pos hp)).mpr (h.speed.le hp)

end Uniform.Weyl.SpectrumData

open HawkingRadiation.Uniform

namespace TinyWall

variable {e : ℕ → Exterior} {J : ℕ → ℕ} (h : TinyWall e (horizonScale ∘ e) J)

def spectral (n : ℕ) := (has_spectrum (thermal_speed (e n) (horizonScale_pos (e n)))
  (a := dyad (J n)) (h.inside n)).choose

theorem spectral_data (n : ℕ) : SpectrumData (thermal (e n) (horizonScale (e n)))
    (horizonScale (e n)) (dyad (J n)) (h.spectral n) :=
  (has_spectrum (thermal_speed (e n) (horizonScale_pos (e n)))
    (a := dyad (J n)) (h.inside n)).choose_spec

def sampleK (n : ℕ) := (h.spectral_data n).sampleHeat
def sampleG (n : ℕ) := (h.spectral_data n).sampleResolvent

theorem sample : Leading.Sample J (exteriorSpectrum ∘ e) h.sampleG h.sampleK := by
  refine ⟨fun n _ hb => (h.spectral_data n).sample_transform hb,?_⟩
  intro b hb L U ε hL _ hε
  filter_upwards [h.heat_bound hb hL hε] with n hn u hu
  exact hn (h.spectral_data n) ((h.spectral_data n).reflectingAt b) u hu.1

theorem sample_true (n : ℕ) : Leading.TrueDiagonal (dyad (J n))
    (optical (thermal (e n) (horizonScale (e n)))) (h.sampleG n) :=
  (h.spectral_data n).sample_true

theorem sample_continuous (n : ℕ) {b : ℝ} (hb : dyad (J n) ≤ b) :
    ContinuousOn (h.sampleK n b) (Ioi 0) :=
  (h.spectral_data n).sample_continuous hb

end TinyWall
end HawkingRadiation
