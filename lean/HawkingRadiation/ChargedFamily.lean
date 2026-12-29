import HawkingRadiation.ChargedImpedance
import HawkingRadiation.FarCompare

/-! # The Reissner–Nordström family in the physical scattering problem

The extension outside the admissible temperature interval is immaterial
to all one-sided limits. The velocity and the wall are expressed in
thermal units.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open ReferenceWave HawkingRadiation.Uniform

def exterior (τ : ℝ) : Exterior :=
  if h : τ ∈ Ioc (0:ℝ) 1 then Angular.chargedExterior h
  else Angular.chargedExterior (show (1:ℝ) ∈ Ioc (0:ℝ) 1 by norm_num)

def spectrum (τ : ℝ) := exteriorSpectrum (exterior τ)
def power (τ : ℝ) := luminosity (spectrum τ)

def mass (τ : ℝ) := 2-τ
def charge (τ : ℝ) := 1-τ

structure Family (e : Exterior) (t τ : ℝ) : Prop extends CoreData e t 1 τ where
  lapse : e.A 1 = 1
  metric : e.g = Layer.RN τ

variable {e : Exterior} {t τ k D N r : ℝ}

theorem exterior_eq (hτ : τ ∈ Ioc (0:ℝ) 1) : exterior τ = Angular.chargedExterior hτ :=
  dite_eq_left hτ

theorem temperature (hτ : τ ∈ Ioc (0:ℝ) 1) : (exterior τ).τ = τ := by
  rw [exterior_eq hτ,Angular.charged_temperature]

theorem smooth (hτ : τ ∈ Ioc (0:ℝ) 1) : Layer.Smooth (exterior τ) := by
  rw [exterior_eq hτ]
  exact Angular.charged_smooth hτ

theorem family (hτ : τ ∈ Ioc (0:ℝ) (1/4)) : Family (exterior τ) (τ/(4*π)) τ := by
  have hh : τ ∈ Ioc (0:ℝ) 1 := ⟨hτ.1,by linarith [hτ.2]⟩
  have ht := hτ.1
  have he : (exterior τ).g = Layer.RN τ := by
    funext x
    rw [exterior_eq hh,Exterior.g]
    exact one_mul _
  have ha : (exterior τ).A 1 = 1 := by rw [exterior_eq hh]; rfl
  refine ⟨⟨zero_lt_one,le_rfl,ha.ge,hτ,?_,?_,?_,?_,by positivity⟩,ha,he⟩
  · rw [ha,mul_one,mul_div_cancel₀ _ (by positivity)]
  · intro r _
    rw [exterior_eq hh]
    exact ⟨rfl,rfl⟩
  · intro r hr
    rw [he,Layer.RN]
    have hr' : 0 < r := by linarith
    have hu : 1/2 ≤ 1-1/r := by field_simp; linarith
    have hv : 1/2 ≤ 1-(1-τ)/r := by field_simp; linarith
    exact (by norm_num : (1:ℝ)/25 ≤ 1/2*(1/2)).trans
      (mul_le_mul hu hv (by norm_num) (le_trans (by norm_num) hu))
  intro x hx
  have hp := (le_div_iff₀ (by positivity : 0 < τ/(4*π))).mpr
    (by linarith : 12*(τ/(4*π)) ≤ x)
  let r := x/(τ/(4*π))
  have hr : 12 ≤ r := hp
  have hr' : 0 < r := by linarith
  rw [thermal,he,Layer.RN]
  have hu : 3/4 ≤ 1-1/r := by field_simp; linarith
  have hv : 3/4 ≤ 1-(1-τ)/r := by field_simp; linarith
  exact (by norm_num : (1:ℝ)/2 ≤ 3/4*(3/4)).trans
    (mul_le_mul hu hv (by norm_num) (le_trans (by norm_num) hu))

structure Cut (w : Probe e t k D N) (τ : ℝ) : Prop extends Family e t τ where
  freq : 0 < k

namespace Family
variable (h : Family e t τ)
include h

theorem scale : τ = 4*π*t := by simpa [h.lapse] using h.charge_eq

theorem M : mass τ ∈ Icc (1:ℝ) 2 := by
  unfold mass
  constructor <;> linarith [h.charge.1,h.charge.2]

theorem q : Charged.charge τ ∈ Icc (0:ℝ) 1 := by
  unfold Charged.charge
  constructor <;> linarith [h.charge.1,h.charge.2]

theorem speed_eq (x : ℝ) :
    thermal e t x = 1 - t*mass τ/x + t^2*Charged.charge τ/x^2 := by
  rw [thermal,h.metric,Layer.RN,div_div_eq_mul_div,div_div_eq_mul_div]
  unfold mass Charged.charge
  ring

theorem mass_pos : 0 < t*mass τ := mul_pos h.time (zero_lt_one.trans_le h.M.1)

theorem gap : 6*(t*mass τ) ≤ t*12 := by
  linarith only [mul_le_mul_of_nonneg_left h.M.2 h.time.le]

theorem outside : t*mass τ < t*12 := by linarith only [h.mass_pos,h.gap]

theorem companion (hk : 0 < k) :
    ∃ v : Wave (schwarzschild (t*mass τ)) k (Ioi (t*mass τ)), Outer.Cut v (t*12) := by
  obtain ⟨_,hg⟩ := Weyl.has_spectrum (Schwarzschild.speed h.mass_pos.le) h.outside
  obtain ⟨v,hv⟩ := hg.reflect_wave k
  exact ⟨v,hk,h.mass_pos.le,h.outside,h.gap,hv⟩

theorem problems {F : ℝ → ℝ} (hD : PhysicalSpectrum (thermal e t) t F) (hk : 0 < k) :
    ∃ N, ∃ w : Probe e t k (F k) N, Cut w τ := by
  obtain ⟨_,hg⟩ := Weyl.has_spectrum (thermal_speed e h.time) h.wall
  obtain ⟨P,Q,ho,hi,_,_,_⟩ := hD k hk
  obtain ⟨w,hw⟩ := hg.reflect_wave k
  exact ⟨P.N (t*12),⟨⟨P,Q,w,ho,hi,hw,(hD.eq_wave hg.speed h.time hk ho hi h.wall).symm,rfl⟩⟩,h,hk⟩

end Family
end HawkingRadiation.Charged
