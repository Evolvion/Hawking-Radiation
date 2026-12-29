import HawkingRadiation.ThroatEqualityProfile
import HawkingRadiation.ThroatEqualityInverse

/-! # Throat geometry at the sharp first-order slope

The lapse converges locally uniformly away from the horizon. For the
rescaled speed the statement extends to the horizon itself. In the
coordinates ϱ = AStar*(r−1)/t and ϑ = t*time, the three diagonal
metric coefficients converge locally uniformly to those of the thermal
patch of AdS₂ × S².
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

private theorem local_of_net {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hc : ContinuousOn f s)
    (h : ∀ z ∈ s, ∀ {p : Filter (ℕ × ℝ)} {n : ℕ × ℝ → ℕ} {x : ℕ × ℝ → ℝ},
      Tendsto n p atTop → Tendsto x p (𝓝[s] z) →
        Tendsto (fun i => F (n i) (x i)) p (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f atTop s := by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  have ht := h z hz (n := Prod.fst) (x := Prod.snd) tendsto_fst tendsto_snd
  exact (((hc _ hz).tendsto.comp tendsto_snd).prodMk_nhds ht).mono_right (nhds_le_uniformity _)

namespace Cold

variable {e : ℕ → Exterior} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
include h he

theorem throat_lapse :
    TendstoLocallyUniformlyOn (fun n z => (e n).A (1+horizonScale (e n)*z))
      (fun _ => AStar) atTop (Ioi 0) := by
  apply local_of_net continuousOn_const
  intro z hz p n x hn hx
  exact (h.throat_profile he (le_refl 60)).lapse_at_scale hn
    (hx.mono_right nhdsWithin_le_nhds) hz

theorem throat_speed :
    TendstoLocallyUniformlyOn
      (fun n z => (e n).g (1+horizonScale (e n)*z)/(horizonScale (e n))^2)
      (fun z => 4*π*z + AStar*z^2) atTop (Ici 0) := by
  apply local_of_net (by fun_prop)
  intro z hz p n x hn hx
  have hs := h.throat_profile he (le_refl 60)
  rcases (show 0 ≤ z from hz).eq_or_lt with rfl|hz'
  · simpa only [Function.comp_apply,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero]
      using hs.speed_at_zero hn hx
  exact hs.speed_at_scale hn (hx.mono_right nhdsWithin_le_nhds) hz'

theorem throat_rigidity :
    TendstoLocallyUniformlyOn (fun n z => (e n).A (1+horizonScale (e n)*z))
      (fun _ => AStar) atTop (Ioi 0) ∧
    TendstoLocallyUniformlyOn
      (fun n z => (e n).g (1+horizonScale (e n)*z)/(horizonScale (e n))^2)
      (fun z => 4*π*z + AStar*z^2) atTop (Ioi 0) :=
  ⟨h.throat_lapse he,(h.throat_speed he).mono Ioi_subset_Ici_self⟩

end Cold

namespace Throat

def radius (e : Exterior) (u : ℝ) := 1+horizonScale e*(u/AStar)
def metricTime (e : Exterior) (u : ℝ) :=
  -e.potential (radius e u)/(horizonScale e)^2
def metricRadial (e : Exterior) (u : ℝ) :=
  (horizonScale e/AStar)^2/e.f (radius e u)
def metricSphere (e : Exterior) (u : ℝ) := (radius e u)^2

variable {e : ℕ → Exterior} {ι : Type*} {p : Filter ι} {n : ι → ℕ} {x : ι → ℝ} {z : ℝ}

theorem metric_limit (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
    (hn : Tendsto n p atTop) (hx : Tendsto x p (𝓝 z)) (hz : 0 < z) :
    Tendsto (fun i => metricTime (e (n i)) (x i)) p (𝓝 (-(z*(z+4*π)))) ∧
    Tendsto (fun i => metricRadial (e (n i)) (x i)) p (𝓝 (1/(z*(z+4*π)))) ∧
    Tendsto (fun i => metricSphere (e (n i)) (x i)) p (𝓝 1) := by
  have hp := AStar_pos
  have hs := h.throat_profile he (le_refl 60)
  have hy := hx.div_const AStar
  have ha := hs.lapse_at_scale hn hy (div_pos hz hp)
  have hg := hs.speed_at_scale hn hy (div_pos hz hp)
  rw [show 4*π*(z/AStar)+AStar*(z/AStar)^2 = z*(z+4*π)/AStar by field_simp; ring] at hg
  refine ⟨?_,?_,?_⟩
  · have hh := (ha.mul hg).neg
    rw [mul_div_cancel₀ _ hp.ne'] at hh
    apply hh.congr'
    filter_upwards with i
    simp only [metricTime,radius,Exterior.potential,Function.comp_apply]
    ring
  · have hh := (ha.div_const (AStar^2)).div hg (by positivity)
    rw [show AStar/AStar^2/(z*(z+4*π)/AStar) = 1/(z*(z+4*π)) by field_simp] at hh
    apply hh.congr'
    filter_upwards [hx.eventually_const_lt hz] with i hi
    have ht := horizonScale_pos (e (n i))
    have hr : 1 < radius (e (n i)) (x i) := lt_add_of_pos_right _ (by positivity)
    have h₁ := (e (n i)).A_pos hr.le
    have h₂ := (e (n i)).f_pos hr
    change (e (n i)).A (radius (e (n i)) (x i))/AStar^2/
      ((e (n i)).g (radius (e (n i)) (x i))/(horizonScale (e (n i)))^2) = _
    unfold metricRadial Exterior.g
    field_simp
  have hh := (((h.scaled.comp hn).mul hy).const_add 1).pow 2
  rw [zero_mul,add_zero,one_pow] at hh
  exact hh

end Throat

open Throat

theorem Cold.throat_metric {e : ℕ → Exterior} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) :
    TendstoLocallyUniformlyOn (metricTime ∘ e) (fun u => -(u*(u+4*π))) atTop (Ioi 0) ∧
    TendstoLocallyUniformlyOn (metricRadial ∘ e) (fun u => 1/(u*(u+4*π))) atTop (Ioi 0) ∧
    TendstoLocallyUniformlyOn (metricSphere ∘ e) (fun _ => 1) atTop (Ioi 0) := by
  refine ⟨?_,?_,?_⟩
  · apply local_of_net (by fun_prop)
    intro z hz p n x hn hx
    exact (metric_limit h he hn (hx.mono_right nhdsWithin_le_nhds) hz).1
  · apply local_of_net (by
      fun_prop (disch := intro u hu; have : 0 < u := hu; positivity))
    intro z hz p n x hn hx
    exact (metric_limit h he hn (hx.mono_right nhdsWithin_le_nhds) hz).2.1
  apply local_of_net continuousOn_const
  intro z hz p n x hn hx
  exact (metric_limit h he hn (hx.mono_right nhdsWithin_le_nhds) hz).2.2

end HawkingRadiation
