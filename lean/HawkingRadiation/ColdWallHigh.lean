import HawkingRadiation.ColdWallCut

/-! # Uniform large-frequency transmission bounds -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

theorem short_price {x : ℝ} (hb : b ∈ Icc 0 (x*8.5)) (hx : x ≤ 0.65) :
    ceiling b (x^2*92) 0.193 1 ≤ 4500*x^2 := by
  have he := ceiling_upper hb.1 (by positivity : 0 ≤ x^2*92)
    (by norm_num : (0:ℝ) ≤ 0.193) zero_le_one
  have hb' := pow_le_pow_left₀ hb.1 hb.2 2
  have hh : x^2 ≤ 0.65^2 := pow_le_pow_left₀ (by linarith [hb.1,hb.2]) hx 2
  have hu : 2*0.193+1*(x^2*92)+1*b ≤ 45 := by linarith [hb.2]
  linarith only [he,hb',mul_le_mul_of_nonneg_left hu (sq_nonneg x),sq_nonneg x]

theorem high_price (ho : Outgoing P) (hi : Incoming Z) (hr : Reflecting w a)
    (ht : 0 < t) (hk : 26 ≤ k) (hw : ColdBox.Wall (thermal e t) t a) :
    P.N a ≤ 92 ∧ P.N a / P.D Z a ≤ 1 + 4500*(k*a)^2 := by
  have hk₀ : 0 < k := by linarith
  have hel : Eligible (k*a) 1 := .inl (min_le_left _ _)
  rcases le_total (k*a) 0.65 with hx | hx
  · obtain ⟨b,hb,hc⟩ := short_cut ho hr ht hk hw hx
    exact ⟨wall_density ho ht hk₀ hw.start hc,
      (row_ceiling ho hi ht hk₀ hw hel hc hb.1 hw.ratio).trans
        (add_le_add_right (short_price hb hx) _)⟩
  have hc := long_cut ho hr ht hk₀ hw.start hx
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.65) hx 2
  have hd : 10.3 ≤ (k*a)^2*92 := by linarith
  have hu := row_ceiling ho hi ht hk₀ hw hel hc le_rfl hw.ratio
  have he := ceiling_upper (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 10.3)
    (by norm_num : (0:ℝ) ≤ 0.193) zero_le_one
  exact ⟨wall_density ho ht hk₀ hw.start
    (hc.enlarge (outgoing_pos ho ht hk₀ hw.start) hd),by linarith only [hu,he,hs]⟩

theorem high_point (hs : t = horizonScale e) (ht : 0 < t) (hk : 26 ≤ k)
    (hw : ColdBox.Wall (thermal e t) t a) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) :
    wallSpectrum e t a k / denom a c₀ c₂ k - exteriorSpectrum e k ≤ 3100*k*a := by
  have hk₀ : 0 < k := by linarith
  obtain ⟨P,Z,w,ho,hi,hr,hd,hn⟩ := physical_data hs ht hw.start hk₀
  rw [hn,hd]
  have he := high_price ho hi hr ht hk hw
  have hg := denom_ge h₀ h₂ a k
  have hp := ho.N_pos ht.le hk₀ hw.start
  have hu := fraction hp (spectrum_pos ho hi ht hk₀ hw.start) hg
    (by positivity : 0 ≤ 4500*(k*a)^2) (by linarith only [he.2,hg])
  refine hu.trans ((mul_le_mul_of_nonneg_right he.1 (by positivity)).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hx := mul_pos hk₀ (ht.trans hw.start)
  have hc : 0 ≤ 3100*(1+4500*(k*a)^2) - 92*4500*(k*a) := by
    linarith only [sq_nonneg (4650*(k*a)-69)]
  linarith only [mul_nonneg hx.le hc]

end HawkingRadiation.Uniform.ColdWall
