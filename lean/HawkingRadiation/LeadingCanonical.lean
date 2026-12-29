import HawkingRadiation.LeadingLocal
import HawkingRadiation.ImpedanceExterior
import HawkingRadiation.TinySpectrum
import HawkingRadiation.FarWall

/-! # The leading heat comparison for physical radiation

The only geometric data here are a sequence of exteriors and a
slowly shrinking wall supplied by the dyadic extraction. Both
the true spectral diagonal and all auxiliary ODEs are constructed.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform Transfer

def sphericalPower (e : Exterior) := luminosity (exteriorSpectrum e)

theorem physical_nonneg (e : Exterior) (k : ℝ) (hk : 0 < k) : 0 ≤ exteriorSpectrum e k := by
  obtain ⟨P,Q,_,_,_,_,hd⟩ := exteriorSpectrum_physical e k hk
  rw [hd,P.D_eq Q (horizonScale_pos e) hk]
  exact div_nonneg zero_le_one (Complex.normSq_nonneg _)

theorem thermal_defect (e : Exterior) {B θ : ℝ} (hb : horizonScale e < B)
    (hθ : 0 ≤ θ) (he : 2*θ ≤ 1 - thermal e (horizonScale e) B) :
    ∀ r ∈ Icc B (2*B), 1+θ ≤ (thermal e (horizonScale e) r)⁻¹ := by
  intro r hr
  have ht := horizonScale_pos e
  have hu := hb.trans_le hr.1
  have hp := ht.trans hu
  have hm := Far.mass_mono e ht hb hu hr.1
  unfold Far.mass at hm
  have hy : θ ≤ 1-thermal e (horizonScale e) r := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hm,mul_le_mul_of_nonneg_left he (ht.trans hb).le,
      mul_le_mul_of_nonneg_right hr.2 hθ]
  have hg := (thermal_speed e ht).pos hu
  rw [← one_div,le_div_iff₀ hg]
  nlinarith [sq_nonneg θ]

namespace TinyWall
open Leading

variable {e : ℕ → Exterior} {J : ℕ → ℕ} {B θ : ℝ}
  (w : TinyWall e (horizonScale ∘ e) J)

include w

theorem sequence {S M : ℕ → ℕ → ℝ → ℝ}
    (hs : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      Split (dyad (J n)) (dyad j) B θ (tinyPhi e (horizonScale ∘ e) J n)
        (w.sampleG n) (S j n) (M j n))
    (hc : ∀ x, 0 < x → ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, |S j n x - M j n x| ≤ ε) :
    Leading.Sequence J (exteriorSpectrum ∘ e) (tinyPhi e (horizonScale ∘ e) J)
      w.sampleG w.sampleK S M B θ := by
  refine ⟨w.large,fun n => exteriorSpectrum_integrable (e n),w.sample,
    fun n _ h => w.sample_continuous n h,hs,?_,?_,?_⟩
  · intro j n hn x hx
    have hu := w.spectral_data n
    have hseg : Weyl.Segment (dyad (J n)) (dyad j)
        (inverse (thermal (e n) (horizonScale (e n)))) :=
      ⟨dyad_pos _,dyad_anti hn,hu.optical_continuous.mono Icc_subset_Ici_self,
        fun r hr => zero_le_one.trans (hu.optical_ge r hr.1.le)⟩
    exact (hseg.left_positive hx (right_mem_Icc.mpr (dyad_anti hn))).1
  · intro x hx
    have hh := small_of_iterated (f := fun j n => tinyPhi e (horizonScale ∘ e) J n (dyad j) x-1)
      (fun _ hε => tiny_phi w hx hε)
    simpa only [zero_add,sub_add_cancel] using hh.add_const 1
  · intro x hx
    exact small_of_iterated (f := fun j n => S j n x-M j n x) (hc x hx)


theorem heat_floor (u : ℝ) (hu : 0 < u) :
    Lower (fun n => Heat.diagonal (exteriorSpectrum (e n)) u) (free u) := by
  obtain ⟨S,M,hs,hc⟩ := w.free_comparison zero_lt_one
  exact pointwise_floor (D := exteriorSpectrum ∘ e)
    (fun n => physical_nonneg (e n)) (fun n => exteriorSpectrum_integrable (e n))
    (w.sequence hs hc).free_floor u hu

theorem leading : Lower (sphericalPower ∘ e) 1 :=
  planck_floor (D := exteriorSpectrum ∘ e) (fun n => physical_nonneg (e n))
    (fun n => exteriorSpectrum_integrable (e n)) w.heat_floor

theorem no_slow_slab (he : Tendsto (sphericalPower ∘ e) atTop (𝓝 1)) (hB : 0 < B)
    (hθ : θ ∈ Ioc (0:ℝ) 1)
    (hs : ∀ᶠ n in atTop, ∀ r ∈ Icc B (2*B),
      1+θ ≤ (thermal (e n) (horizonScale (e n)) r)⁻¹) : False := by
  obtain ⟨S,M,h₁,h₂⟩ := w.comparison hB (Ioc_subset_Icc_self hθ) hs
  have hp := (w.sequence h₁ h₂).slab_floor hB hθ.1.le
  have hn (n : ℕ) := physical_nonneg (e n)
  have hi (n : ℕ) := exteriorSpectrum_integrable (e n)
  have hl := heat_rigidity (D := exteriorSpectrum ∘ e) hn hi w.heat_floor he
  have ht := Probe.limit (q := slab hB) (D := exteriorSpectrum ∘ e) hn hi hl
  have hh := hp.limit_le ht
  exact (not_le_of_gt (lt_add_of_pos_right _ (div_pos
    (mul_pos hθ.1 (Heat.Slab.amount_pos hB)) (by norm_num)))) hh

end TinyWall
end HawkingRadiation
