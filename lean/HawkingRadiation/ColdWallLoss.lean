import HawkingRadiation.ColdWallMiddle

/-! # Fractional losses for small and large frequencies -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

theorem fraction {N D B L : ℝ} (hN : 0 < N) (hD : 0 < D)
    (hB : 1 ≤ B) (hL : 0 ≤ L) (he : N/D ≤ B+L) :
    N/B-D ≤ N*(L/(1+L)) := by
  have hp := zero_lt_one.trans_le hB
  have hu : N/(B+L) ≤ D := (div_le_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ hD).mp he)
  refine (sub_le_sub_left hu _).trans ?_
  have hj : 1+L ≤ B*(B+L) := by nlinarith
  rw [show N/B-N/(B+L) = N*(L/(B*(B+L))) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hL (by positivity) hj) hN.le

theorem low_fraction (hd : 0 ≤ d) :
    (d*(0.4+0.46*d))/(1+d*(0.4+0.46*d)) ≤ 1.126*(d/(1+d)) := by
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 0 ≤ (1449*d-5120)^2 := sq_nonneg _
  have hj : 0 ≤ 0.726-0.4096*d+0.05796*d^2 := by
    nlinarith
  linarith only [mul_nonneg hd hj]

theorem low_ceiling (hb : 0 ≤ b) (hd : 0 ≤ d) (hq : 0 ≤ q) (h : b+2*q ≤ 0.4) :
    ceiling b d q 0.46 ≤ b^2+d*(0.4+0.46*d) := by
  have he := ceiling_upper hb hd hq (by norm_num : (0:ℝ) ≤ 0.46)
  linarith only [he,mul_le_mul_of_nonneg_left (show 2*q+0.46*b ≤ 0.4 by linarith) hd,sq_nonneg b]

theorem low_discount (ho : Outgoing P) (hi : Incoming Z) (ht : 0 < t) (hk : 0 < k)
    (hw : ColdBox.Wall (thermal e t) t a)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (hx : k*a ≤ 0.33) (hq : (t/a)^2 ≤ q)
    (hd : Circle (P.M a).re (P.M a).im b d) (hb : 0 ≤ b) (hbq : b+2*q ≤ 0.4)
    (h₁ : b^2 ≤ c₀*a^2) :
    P.N a / denom a c₀ c₂ k - P.D Z a ≤ P.N a * (1.126*(d/(1+d))) := by
  have hn := ho.N_pos ht.le hk hw.start
  have hp := outgoing_pos ho ht hk hw.start
  have hnn := hp.le.trans (hd.height hp)
  have he := row_ceiling ho hi ht hk hw (ρ := 0.46) (.inr ⟨rfl,hx⟩) hd hb hq
  have hj := low_ceiling hb hnn ((sq_nonneg _).trans hq) hbq
  have hu : 1 + b^2 ≤ denom a c₀ c₂ k := by
    unfold denom
    linarith only [h₁, show 0 ≤ a^2*(c₂*k^2*(1+k^2/50)) by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (low_fraction hnn) hn.le)
  exact fraction hn (spectrum_pos ho hi ht hk hw.start) (denom_ge h₀ h₂ _ _)
    (by positivity) (by linarith only [he,hj,hu])

end HawkingRadiation.Uniform.ColdWall
