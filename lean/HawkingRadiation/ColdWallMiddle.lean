import HawkingRadiation.ColdWallDisk

/-! # From finite certificates to continuous middle frequencies -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

theorem middle (hs : t = horizonScale e) (ht : 0 < t) (hw : ColdBox.Wall (thermal e t) t a)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (hk : 0 < k) (hm : Mid (thermal e t) t a c₀ c₂ k) :
    wallSpectrum e t a k / denom a c₀ c₂ k ≤ exteriorSpectrum e k := by
  obtain ⟨l,A,K,h₁,R,u,v,z,p,q,T,H,ρ,hc,hl,hla,haA,hK,hq,hoff,hcut,hρ,_,hH,hbound⟩ := hm
  obtain ⟨P,Z,w,ho,hi,hr,hd,hn⟩ := physical_data hs ht hw.start hk
  rw [hd,hn,div_le_iff₀ (denom_pos h₀ h₂ _ _),mul_comm,← div_le_iff₀ (spectrum_pos ho hi ht hk hw.start)]
  have hg := thermal_speed e ht
  have ha := ht.trans hw.start
  have hcmp := Slab.reflection hg hk hK hr hw.start hl hla haA hc
  have hphase := Slab.phase hg hk hw.start hla haA hcmp hoff
  have hcircle := disk_scaled ho hr ht hk hw.start hcmp.le hcmp.positive hcmp.floor
    hcmp.matchAt.1 hH hcut
  have hka := mul_pos hk ha
  have hka' := mul_le_mul hK haA ha.le (hk.trans_le hK).le
  have hρ' : min 1 (0.41+0.82*(k*a)^2) ≤ ρ := by
    refine le_trans ?_ hρ
    gcongr
  have hp : 0 ≤ ρ := (show 0 ≤ min 1 (0.41+0.82*(k*a)^2) by positivity).trans hρ'
  have he := row_ceiling ho hi ht hk hw (.inl hρ') hcircle hphase.1 hq
  have hj := ceiling_mono hphase.1 hphase.2 hH hp q
  have hq' := (sq_nonneg _).trans hq
  have hu := Q_mono hka.le hka' hH hp hq' T
  have hv := mul_le_mul hu (pow_le_pow_left₀ hk.le hK 2) (sq_nonneg _) (Q_nonneg hH hp hq' _ _)
  unfold denom
  linarith only [he,hj,mul_le_mul_of_nonneg_left (hv.trans hbound) (sq_nonneg a)]

end HawkingRadiation.Uniform.ColdWall
