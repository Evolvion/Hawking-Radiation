import HawkingRadiation.ColdWallTail
import HawkingRadiation.GaussianJensen

/-! # Thermal transmission lower bound from verified wall data -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

/-- The certificate needs discrete checks only between the two cutoffs.
The resolvent controls the low tail and the Planck factor the high tail. -/
theorem certified_loss {cost : ℝ} (hs : t = horizonScale e) (ht : 0 < t)
    (hw : ColdBox.Wall (thermal e t) t a) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂)
    (hl : Low (thermal e t) t a c₀ K cost)
    (hm : ∀ k ∈ Icc K 26, Mid (thermal e t) t a c₀ c₂ k) :
    discounted (wallSpectrum e t a) a c₀ c₂ - a*(cost+0.0015) ≤
      luminosity (exteriorSpectrum e) := by
  obtain ⟨E,hi,hb,hp,he⟩ := low hs ht hw h₀ h₂ hl
  have ha := ht.trans hw.start
  have h₁ := discounted_integrable (wall_data (e := e) ht hw.start).finite h₀ h₂ a
  have h₂' := exteriorSpectrum_integrable e
  have hu : ∀ k ∈ Ioi (0:ℝ), diff e t a c₀ c₂ k ≤ E k + a*high k := by
    intro k hk
    have hn := hp k hk
    have hj := mul_nonneg ha.le (high_nonneg k)
    rcases le_or_gt k K with h | h
    · exact (he k ⟨hk,h⟩).trans (le_add_of_nonneg_right hj)
    rcases le_or_gt k 26 with h' | h'
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (middle hs ht hw h₀ h₂ hk (hm k ⟨h.le,h'⟩))) (weight_pos hk).le).trans (add_nonneg hn hj)
    · exact (high_loss hs ht h' hw h₀ h₂).trans (le_add_of_nonneg_left hn)
  have ho := setIntegral_mono_on (h₁.sub h₂') (hi.add (high_int.const_mul a)) measurableSet_Ioi
    (fun k hk => by simpa only [Pi.sub_apply,Pi.add_apply,sub_mul,diff] using hu k hk)
  simp only [Pi.sub_apply,Pi.add_apply] at ho
  rw [integral_sub h₁ h₂',integral_add hi (high_int.const_mul a),integral_const_mul] at ho
  rw [discounted,luminosity_weight]
  linarith only [ho,hb,mul_le_mul_of_nonneg_left high_integral ha.le]

end HawkingRadiation.Uniform.ColdWall
