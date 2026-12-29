import HawkingRadiation.ColdWallChain
import HawkingRadiation.ColdWallCircle
import HawkingRadiation.ColdWallRow
import HawkingRadiation.ColdWallShear

/-! # Disk bounds from physical reflecting solutions -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

theorem outgoing_pos (ho : Outgoing P) (ht : 0 < t) (hk : 0 < k) (ha : t < a) :
    0 < (P.M a).im := by
  rw [ho.M_im ht.le ha]
  exact mul_pos (sq_pos_of_pos (mul_pos hk (ht.trans ha))) (ho.N_pos ht.le hk ha)

theorem spectrum_pos (ho : Outgoing P) (hi : Incoming Z) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) : 0 < P.D Z a := by
  rw [P.D_eq Z ht hk]
  exact one_div_pos.mpr (ho.W_pos hi ht hk ha)

theorem disk (ho : Outgoing P) (hw : Reflecting w a) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) (haR : a ≤ R) (hp : ∀ x ∈ Icc a R, 0 < w.u x)
    (hu : 0 < u) (hu' : u ≤ w.u R) (hd : 0 ≤ d)
    (hh : a^2*Complex.normSq (P.field R) ≤ d*u^2) :
    Circle (P.M a).re (P.M a).im (θ w a R) d := by
  have hf := Complex.normSq_pos.mpr (ho.F_ne_zero ht.le hk ha)
  have ha₀ := ht.trans ha
  have hR := hp R (right_mem_Icc.mpr haR)
  have he := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hu' 2) hd)
  suffices he' : Complex.normSq (P.M a-(θ w a R : ℂ)) ≤ d*(P.M a).im by
    simpa only [Circle,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_im,Complex.ofReal_re,sub_zero,sq] using he'
  rw [ho.reduction hw (thermal_speed e ht) hk ha haR hp,Complex.normSq_div,
    Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,
    ho.M_im ht.le ha,Solution.N]
  field_simp
  linarith

theorem disk_scaled (ho : Outgoing P) (hw : Reflecting w a) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) (haR : a ≤ R) (hp : ∀ x ∈ Icc a R, 0 < w.u x)
    (hu : 0 < u) (hu' : u ≤ w.u R) (hH : 0 ≤ H)
    (hh : exp (V (thermal e t) R/k) ≤ H*(k*R*u)^2 ∨
      k*R ≤ 1.2 ∧ 3.23^2 ≤ H*(k*R)^4*u^2) :
    Circle (P.M a).re (P.M a).im (θ w a R) ((k*a)^2*H) := by
  have hr := ha.trans_le haR
  have hR := ht.trans hr
  have ha₀ := ht.trans ha
  apply disk ho hw ht hk ha haR hp hu hu' (by positivity)
  rcases hh with hh | ⟨hl,hh⟩
  · have he := (ho.field_bound (thermal_speed e ht) hk hr).trans
      ((exp_le_exp.mpr (div_le_div_of_nonneg_right (tail_le_V e ht hr) hk.le)).trans hh)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hR)
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a)]
  · have he := (row_sharp ho ht hk hr hl).trans hh
    apply le_of_mul_le_mul_left _ (show 0 < k^2*R^4 by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a)]

theorem row_ceiling (ho : Outgoing P) (hi : Incoming Z) (ht : 0 < t) (hk : 0 < k)
    (hw : ColdBox.Wall (thermal e t) t a)
    (hρ : Eligible (k*a) ρ)
    (hd : Circle (P.M a).re (P.M a).im b d) (hb : 0 ≤ b) (hq : (t/a)^2 ≤ q) :
    P.N a / P.D Z a ≤ 1 + ceiling b d q ρ := by
  have hp := outgoing_pos ho ht hk hw.start
  have hρ' := hρ.pos
  have he := hd.maximal hp hb hρ' ((sq_nonneg _).trans hq)
  have he' := row_discount ho hi ht hk hw hρ
  unfold charge at he
  linarith only [he,he',mul_le_mul_of_nonneg_right hq hp.le]

theorem wall_density (ho : Outgoing P) (ht : 0 < t) (hk : 0 < k) (ha : t < a)
    (hd : Circle (P.M a).re (P.M a).im b ((k*a)^2*H)) : P.N a ≤ H := by
  have hy := hd.height (outgoing_pos ho ht hk ha)
  rw [ho.M_im ht.le ha] at hy
  exact le_of_mul_le_mul_left hy (sq_pos_of_pos (mul_pos hk (ht.trans ha)))

theorem physical_data (hs : t = horizonScale e) (ht : 0 < t) (ha : t < a) (hk : 0 < k) :
    ∃ (P Z : Solution (thermal e t) k (Ioi t)) (w : Wave (thermal e t) k (Ioi t)),
      Outgoing P ∧ Incoming Z ∧ Reflecting w a ∧
        exteriorSpectrum e k = P.D Z a ∧ wallSpectrum e t a k = P.N a := by
  have he := exteriorSpectrum_physical e
  rw [← hs] at he
  have hu := wall_data (e := e) ht ha
  obtain ⟨P,Z,ho,hi,_⟩ := he k hk
  obtain ⟨w,hw⟩ := hu.reflect_wave k
  exact ⟨P,Z,w,ho,hi,hw,he.eq_wave hu.speed ht hk ho hi hu.start,
    FixedWall.canonical hu.speed ht.le hu.start hk ho⟩

end HawkingRadiation.Uniform.ColdWall
