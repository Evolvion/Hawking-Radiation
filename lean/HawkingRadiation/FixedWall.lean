import HawkingRadiation.WallDifference
import HawkingRadiation.PhysicalComparison

/-! # Physical and comparison walls at a common fixed cut

At any sufficiently distant cut define the wall spectrum by the outgoing
solution. The Weyl representation gives an integrated ordering. The
smooth reference is exactly Schwarzschild beyond its finite matter layer,
so its physical and comparison walls agree there.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Weyl Transfer ReferenceWave.Outer

def density (g : ℝ → ℝ) (t a : ℝ) : ℝ → ℝ := by
  classical
  exact if h : ∃ N, SpectrumData g t a N then h.choose else fun _ => 0

def actual (e : Exterior) (t ρ : ℝ) := density (thermal e t) t (t*ρ)
def model (e : Exterior) (t ρ : ℝ) :=
  density (schwarzschild (t*e.Mg ρ)) (t*e.Mg ρ) (t*ρ)

variable {e : Exterior} {t ρ a k m : ℝ} {g : ℝ → ℝ}

theorem spec (hg : Speed g t) (ha : t < a) : SpectrumData g t a (density g t a) := by
  have hh := has_spectrum hg ha
  rw [density,dite_eq_left hh]
  exact hh.choose_spec

theorem actual_data (e : Exterior) (ht : 0 < t) (hρ : 1 < ρ) :
    SpectrumData (thermal e t) t (t*ρ) (actual e t ρ) :=
  spec (thermal_speed e ht) (lt_mul_of_one_lt_right ht hρ)

theorem model_data (ht : 0 < t) (hρ : 60 ≤ ρ) (hm : e.Mg ρ ≤ 3) :
    SpectrumData (schwarzschild (t*e.Mg ρ)) (t*e.Mg ρ) (t*ρ) (model e t ρ) := by
  have hr : 1 ≤ ρ := by linarith
  have hp := zero_lt_one.trans_le ((e.mass_ge_one hr).trans (e.M_le_Mg hr))
  exact spec (Schwarzschild.speed (mul_pos ht hp).le)
    (mul_lt_mul_of_pos_left (by linarith) ht)

theorem canonical {P : Solution g k (Ioi t)} (hg : Speed g t) (ht : 0 ≤ t)
    (ha : t < a) (hk : 0 < k) (ho : Outgoing P) : density g t a k = P.N a := by
  have h := spec hg ha
  obtain ⟨p,hp,he⟩ := h.waves k hk
  obtain ⟨w,hw⟩ := h.reflect_wave k
  exact he.trans (ReferenceWave.wall_eq ht ht ha ha (fun _ _ => rfl) hw hw hp ho)

theorem actual_waves (e : Exterior) (hs : e.τ = 4*π*t) (hρ : 1 < ρ) (hk : 0 < k) :
    ∃ (P Q : Solution (thermal e t) k (Ioi t)) (w : Wave (thermal e t) k (Ioi t)),
      Outgoing P ∧ Incoming Q ∧ Reflecting w (t*ρ) ∧
        exteriorSpectrum e k = P.D Q (t*ρ) ∧ actual e t ρ k = P.N (t*ρ) := by
  have ht : 0 < t := by
    have hh := e.temperature.1
    rw [hs] at hh
    exact pos_of_mul_pos_right hh (by positivity)
  have he : horizonScale e = t := by rw [horizonScale,hs]; field_simp
  have hh := exteriorSpectrum_physical e
  rw [he] at hh
  have hu := actual_data e ht hρ
  obtain ⟨P,Q,ho,hi,_⟩ := hh k hk
  obtain ⟨w,hw⟩ := hu.reflect_wave k
  exact ⟨P,Q,w,ho,hi,hw,hh.eq_wave hu.speed ht hk ho hi hu.start,
    canonical hu.speed ht.le hu.start hk ho⟩

theorem model_mass (ht : 0 < t) (hρ : 60 ≤ ρ) (hm : e.Mg ρ ≤ 3) :
    AtMass (model e t ρ) (t*e.Mg ρ) (t*ρ) := by
  have h := model_data ht hρ hm
  have hr : 1 ≤ ρ := by linarith
  have hp := zero_lt_one.trans_le ((e.mass_ge_one hr).trans (e.M_le_Mg hr))
  refine ⟨h.finite,(mul_pos ht hp).le,h.start,?_,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  intro k hk
  obtain ⟨P,hP,hE⟩ := h.waves k hk
  obtain ⟨w,hw⟩ := h.reflect_wave k
  exact ⟨⟨w,P,hw,hP,hE.symm⟩⟩

theorem order (ht : 0 < t) (hρ : 60 ≤ ρ) (hm : e.Mg ρ ≤ 3) :
    luminosity (model e t ρ) ≤ luminosity (actual e t ρ) := by
  have hr : 1 < ρ := by linarith
  have hs := model_data ht hρ hm
  have hg := actual_data e ht hr
  have cont {j : ℝ → ℝ} {l : ℝ} (hj : Speed j l) (hl : l < t*ρ) :
      ContinuousOn (fun r => (j r)⁻¹) (Ici (t*ρ)) :=
    fun r hu => ((hj.diff (hl.trans_le hu)).continuousAt.inv₀
      (hj.pos (hl.trans_le hu)).ne').continuousWithinAt
  rw [luminosity_integral,luminosity_integral]
  exact (Heat.continuous_speed_order (ht.trans hg.start)
    (cont hs.speed hs.start) (cont hg.speed hg.start)
    (fun _ hu => inv_pos.mpr (hs.speed.pos (hs.start.trans_le hu)))
    (fun _ hu => (inv_le_inv₀ (hs.speed.pos (hs.start.trans_le hu))
      (hg.speed.pos (hg.start.trans_le hu))).mpr (thermal_speed_order _ ht hr hu))
    hs.represents hg.represents hs.finite hg.finite).2

theorem matched_mass {α δ μ : ℝ} (h : Angular.Matched e α δ μ) (hr : 6 ≤ ρ) :
    e.Mg ρ = μ := by
  have hp : 0 < ρ := by linarith
  rw [Exterior.Mg,h.speed_eq hr]
  field_simp
  ring

theorem matched_model {α δ μ : ℝ} (h : Angular.Matched e α δ μ)
    (ht : 0 < t) (hρ : 60 ≤ ρ) :
    luminosity (model e t ρ) = luminosity (actual e t ρ) := by
  have he := matched_mass h (show 6 ≤ ρ by linarith)
  have hm := model_data (e := e) ht hρ (by linarith [h.mass.2])
  have hg := actual_data e ht (show 1 < ρ by linarith)
  have hp : 0 ≤ t*e.Mg ρ := by rw [he]; exact mul_nonneg ht.le h.mass.1
  have hs : ∀ x ≥ t*ρ, schwarzschild (t*e.Mg ρ) x = thermal e t x := by
    intro x hx
    have hu := (le_div_iff₀ ht).mpr (show ρ*t ≤ x by linarith)
    rw [thermal,h.speed_eq (by linarith : 6 ≤ x/t),he,schwarzschild,div_div_eq_mul_div]
    ring
  rw [luminosity_integral,luminosity_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  obtain ⟨P,hP,hp'⟩ := hm.waves k hk
  obtain ⟨Q,hQ,hq'⟩ := hg.waves k hk
  obtain ⟨u,hu⟩ := hm.reflect_wave k
  obtain ⟨v,hv⟩ := hg.reflect_wave k
  exact congrArg (· * weight k)
    (hp'.trans ((ReferenceWave.wall_eq hp ht.le hm.start hg.start hs hu hv hP hQ).trans hq'.symm))

theorem reference_model (hρ : 60 ≤ ρ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), (reference τ).Mg ρ ≤ 2 ∧
      ∀ t > 0, luminosity (model (reference τ) t ρ) = luminosity (actual (reference τ) t ρ) := by
  filter_upwards [Angular.reference_matching] with τ hh
  obtain ⟨δ,μ,hm⟩ := hh
  exact ⟨(matched_mass hm (by linarith : 6 ≤ ρ)).trans_le hm.mass.2,
    fun _ ht => matched_model hm ht hρ⟩

end HawkingRadiation.FixedWall
