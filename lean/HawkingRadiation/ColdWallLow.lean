import HawkingRadiation.ColdWallLoss

/-! # Low frequencies and the interior diagonal resolvent -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

def pole (a p R : ℝ) := 3.23*a/(p*R^2)

def budget (s p : ℝ) := 1.126*15*s^2/(π^4*p^2)

def sample (N φ : ℝ → ℝ) (s k : ℝ) := k^2*N k*φ k^2/(k^2+s^2)

theorem weight_lower_freq (hk : 0 < k) : weight k ≤ 15*k^2/π^4 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Spectrum.p,div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hk))]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp k) (sq_nonneg k)]

theorem pole_disk {p : ℝ} (ho : Outgoing P) (hr : Reflecting w a)
    (ht : 0 < t) (hk : 0 < k) (ha : t < a) (haR : a ≤ R)
    (hv : ∀ x ∈ Icc a R, 0 < w.u x) (hp : 0 < p) (hu : p ≤ w.u R)
    (hcut : k*R ≤ 1.2) :
    Circle (P.M a).re (P.M a).im (θ w a R) ((pole a p R)^2/k^2) := by
  have ha₀ := ht.trans ha
  have hR := ha₀.trans_le haR
  apply disk ho hr ht hk ha haR hv hp hu (by positivity)
  have he := row_sharp ho ht hk (ha.trans_le haR) hcut
  unfold pole
  field_simp
  linarith only [he]

theorem low_sample {p s : ℝ} {N φ : ℝ → ℝ} (hk : 0 < k) (hp : 0 < p) (hn : 0 ≤ N k)
    (hs : 0 < s) (hφ : p ≤ φ k) :
    N k*(1.126*(s^2/k^2/(1+s^2/k^2)))*weight k ≤ budget s p*sample N φ s k := by
  refine (mul_le_mul_of_nonneg_left (weight_lower_freq hk) (by positivity)).trans ?_
  unfold sample budget
  have he := pow_le_pow_left₀ hp.le hφ 2
  rw [show 1+s^2/k^2 = (k^2+s^2)/k^2 by field_simp,div_div_div_cancel_right₀ (by positivity)]
  field_simp
  gcongr

theorem budget_bound {p : ℝ} (ha : 0 < a) (hp : 0 < p) (hR : 0 < R) :
    budget (pole a p R) p * (π/(2*pole a p R*R^2)) ≤ a*(0.882/(p^3*R^4)) := by
  unfold budget pole
  field_simp
  have hπ : 3.14 < π := by linarith [pi_gt_d20]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) hπ.le 3]

def diff (e : Exterior) (t a c₀ c₂ k : ℝ) :=
  (wallSpectrum e t a k / denom a c₀ c₂ k - exteriorSpectrum e k)*weight k

theorem low {cost : ℝ} (hs : t = horizonScale e) (ht : 0 < t)
    (hw : ColdBox.Wall (thermal e t) t a)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (hlow : Low (thermal e t) t a c₀ K cost) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Ioi 0) ∧ (∫ k in Ioi 0, E k) ≤ a*cost ∧
      (∀ k, 0 < k → 0 ≤ E k) ∧ ∀ k ∈ Ioc 0 K, diff e t a c₀ c₂ k ≤ E k := by
  obtain ⟨l,A,h₁,R,u,v,z,p,q,p₀,T,hc,hl,hla,haA,hK,hq,hu,hp,hR,hoff,hT,hb,hc₀,he,hka⟩ :=
    hlow
  have ha := ht.trans hw.start
  have hg := thermal_speed e ht
  have hdata := wall_data (e := e) ht hw.start
  choose Y hyr using hdata.reflect_wave
  have haR := (Slab.reflection hg hK le_rfl (hyr K) hw.start hl hla haA hc).le
  have hR₀ := ha.trans_le haR
  have hp₀ : 0 < p₀ := by linarith
  let s := pole a p₀ R
  let N := wallSpectrum e t a
  let φ (k : ℝ) := (Y k).u R
  have hs₀ : 0 < s := by unfold s pole; positivity
  have hb₀ : 0 ≤ budget s p₀ := by unfold budget; positivity
  have hi := hdata.fatou (φ := φ) hs₀ haR (fun k _ => ⟨Y k,hyr k,rfl⟩)
  refine ⟨fun k => budget s p₀*sample N φ s k,hi.1.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hi.2 hb₀).trans ((budget_bound ha hp₀ hR₀).trans
      (mul_le_mul_of_nonneg_left he ha.le))
  · intro k hk
    have hn : 0 < N k := hdata.pos hk
    unfold sample
    positivity
  intro k hk'
  obtain ⟨hk,hkK⟩ := hk'
  obtain ⟨P,Z,w,ho,hi',_,hd,hn⟩ := physical_data hs ht hw.start hk
  have hcmp := Slab.reflection hg hk hkK (hyr k) hw.start hl hla haA hc
  have hφ : p₀ ≤ φ k := hu.trans hcmp.matchAt.1
  have hphase := Slab.phase hg hk hw.start hla haA hcmp hoff
  have hcircle := pole_disk ho (hyr k) ht hk hw.start haR hcmp.positive hp₀ hφ
    ((mul_le_mul_of_nonneg_right hkK hR₀.le).trans hR)
  have hka' := mul_le_mul hkK haA ha.le hK.le
  have hb' : θ (Y k) a R+2*q ≤ 0.4 := by
    linarith only [hb,hphase.2,mul_le_mul_of_nonneg_right hka' hT]
  have hcc : (θ (Y k) a R)^2 ≤ c₀*a^2 := by
    have hh := hphase.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hkK ha.le) hT)
    exact (pow_le_pow_left₀ hphase.1 hh 2).trans (by
      linarith only [mul_le_mul_of_nonneg_right hc₀ (sq_nonneg a)])
  refine le_trans ?_ (low_sample (N := N) (φ := φ) hk hp₀ (hdata.pos hk).le hs₀ hφ)
  unfold diff N
  rw [hd,hn]
  exact mul_le_mul_of_nonneg_right
    (low_discount ho hi' ht hk hw h₀ h₂ (hka'.trans hka) hq hcircle hphase.1 hb' hcc)
    (weight_pos hk).le

end HawkingRadiation.Uniform.ColdWall
