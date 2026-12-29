import HawkingRadiation.ColdBoxAssembly
import HawkingRadiation.ColdWallCertified

/-! # The conversion from wall radius to temperature
The coarse squared ratio 0.193 used in the disk estimates would lose
a little too much here. Retain the actual radius 2.28 in the envelope.
-/
open Set Real

namespace HawkingRadiation.Uniform.ColdBox

private theorem radius_gain {e : Exterior} {a : ℝ} (he : Quiet e)
    (hw : Wall (speed e) (horizonScale e) a) : e.τ/8 < 0.69*a := by
  let t := horizonScale e
  have ht := horizonScale_pos e
  have he' : speed e (2.28*t) < 0.35 := by
    change e.g (2.28*horizonScale e/horizonScale e) < _
    rw [mul_div_cancel_right₀ _ ht.ne']
    refine (speed_profile e (by norm_num)).trans_lt ((min_le_right _ _).trans_lt ?_)
    norm_num
    linarith only [he.cold]
  have ha : 2.28*t < a := by
    by_contra! h
    exact he'.not_ge (hw.floor _ ⟨h,by unfold t; linarith [he.scale]⟩)
  have heq : e.τ = 4*π*t := by unfold t horizonScale; field_simp
  linarith only [heq,ha,mul_le_mul_of_nonneg_right Warm.pi_hi ht.le,
    show 0 < t from ht]

theorem conclude (h : Span 0 42000) (e : Exterior) (hτ : e.τ ≤ 0.11) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  by_contra! hle
  have he : Quiet e := ⟨hτ,hle⟩
  obtain ⟨a,hw,ha⟩ := he.global.1
  have ht := horizonScale_pos e
  have ha' : a ∈ Icc (read 0) (read 42000) := by
    rw [show read 0 = 0 by norm_num [read],show read 42000 = 0.042 by norm_num [read,scale]]
    exact ⟨(ht.trans hw.start).le,ha⟩
  obtain ⟨c₀,c₂,K,cost,h₀,h₂,hl,hm,hg⟩ := h e a he hw ha'
  have hh := ColdWall.certified_loss rfl ht hw h₀ h₂ hl hm
  linarith only [radius_gain he hw,hg,hh,hle]

end HawkingRadiation.Uniform.ColdBox
