import HawkingRadiation.InnerMajorant

/-! # From outgoing traces and the optical budget to a pointwise expansion -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner
open Transfer Density HawkingRadiation.Uniform

structure Sample (e : Exterior) (t ρ π₀ b C δ B : ℝ) (N : ℝ → ℝ) (signed : Prop) : Prop where
  core : Core e t (startTime ρ π₀ t e) (path ρ π₀ t e)
  wall : 60 ≤ ρ
  limit : ρ ≤ B
  floor : Floor ρ (1/B) e
  phase : π₀ ∈ Icc 0 B
  small : cap B (6*scaleLog t)^7*t ≤ 1/100
  log : 1 ≤ scaleLog t
  cutoff : b ∈ Ioc 0 B
  narrow : b*√t ≤ 1
  bound : C ∈ Icc 1 B
  drift : δ ∈ Icc 0 C
  cost : budget (startTime ρ π₀ t e) (speed e t (path ρ π₀ t e)) ≤ B*t
  finite : FinitePower N
  disk : ∀ k > 0, ∃ P : Solution (thermal e t) k (Ioi t),
    Outgoing P ∧ N k = P.N (t*ρ) ∧ Disk t ρ π₀ k (N k) b C δ (P.M (t*ρ)) ∧
      (signed → k ∈ band b t → -C*k^2*t^2 ≤ (P.M (t*ρ)).re/ρ^2)

namespace Sample

variable {e : Exterior} {t ρ π₀ b C δ B k m q : ℝ} {N : ℝ → ℝ} {signed : Prop}
    (h : Sample e t ρ π₀ b C δ B N signed)
include h

theorem large : 60 ≤ B := h.wall.trans h.limit
theorem pos : 0 < B := by linarith only [h.large]
theorem one : 1 ≤ B := by linarith only [h.large]
theorem wall_gt : 1 < ρ := by linarith only [h.wall]
theorem Cpos : 0 < C := zero_lt_one.trans_le h.bound.1

theorem prepare {a : ℝ} (hk : k ∈ Ioc 0 q) (hq : B ≤ q) (hq' : q ≤ cap B (6*scaleLog t))
    (ha : a ∈ Icc 0 1) (hm : |m-k*t*π₀| ≤ q^3*t^2+q*t*a) :
    Setup e t (startTime ρ π₀ t e) k ρ π₀ m q a (path ρ π₀ t e) := by
  have hp := h.pos.trans_le hq
  have ht := h.core.pos
  have hx := h.one.trans hq
  have hr := zero_lt_one.trans h.wall_gt
  have hl := h.limit.trans hq
  have hh : q^7*t ≤ 1/100 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le hq' 7) ht.le).trans h.small
  have hg : q*t ≤ 1 := by
    linarith only [hh,mul_le_mul_of_nonneg_right (le_self_pow₀ hx (by norm_num : (7:ℕ) ≠ 0)) ht.le]
  refine ⟨h.core,h.wall,hl,hk,?_,⟨h.phase.1,h.phase.2.trans hq⟩,hg,ha,rfl,?_,hm,
    h.cost.trans (mul_le_mul_of_nonneg_right hq ht.le)⟩
  · intro x hy
    exact (one_div_le_one_div_of_le h.pos hq).trans (h.floor x hy)
  have hk' := hk.1
  have hπ := h.phase.1
  have hi : k*t*π₀ ≤ q*t*q := by gcongr; exact hk.2; exact h.phase.2.trans hq
  have hu := abs_sub_le m (k*t*π₀) 0
  rw [sub_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ k*t*π₀)] at hu
  have hm' : |m| ≤ 3*q^2*t := by
    linarith only [hm,hu,hi,mul_le_mul_of_nonneg_left hg (show 0 ≤ q^2*t by positivity),
      mul_le_mul_of_nonneg_left (ha.2.trans hx) (mul_pos hp ht).le]
  have hv : ρ^2*|m| ≤ 1 := by
    have hu := mul_le_mul (pow_le_pow_left₀ hr.le hl 2) hm' (abs_nonneg _) (sq_nonneg _)
    linarith only [hu,hh,mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hx (by norm_num : 4 ≤ 7)) ht.le]
  have he := pow_le_pow_left₀ (by positivity) hv 2
  rw [mul_pow,sq_abs] at he
  exact (le_of_eq (by ring)).trans (he.trans_eq (by norm_num))

theorem zero (hk : k ∈ Ioc (0:ℝ) 1) :
    Setup e t (startTime ρ π₀ t e) k ρ π₀ 0 B 1 (path ρ π₀ t e) := by
  have ht := h.core.pos
  have hp := h.pos
  have hg := hk.1
  have hπ := h.phase.1
  apply h.prepare ⟨hk.1,hk.2.trans h.one⟩ le_rfl (cap_ge hp.le (by linarith only [h.log]))
    (right_mem_Icc.mpr zero_le_one)
  rw [zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ k*t*π₀)]
  have he : k*t*π₀ ≤ 1*t*B := by gcongr; exact hk.2; exact h.phase.2
  linarith only [he,show 0 ≤ B^3*t^2 by positivity]

theorem on_band (hk : k ∈ band b t) :
    ∃ (M : ℂ) (p : Projected e t k ρ (exteriorSpectrum e k) (N k) M),
      Ready p (startTime ρ π₀ t e) π₀ (cap B k) (δ/C) (path ρ π₀ t e) ∧
      (signed → -(cap B k^3*t^2) ≤ M.re/ρ^2) := by
  have ht := h.core.pos
  have hB := h.pos
  have hb := h.cutoff.1
  have hc := h.Cpos
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk.1
  have hr := cap_ge hB.le hk'
  have hu := cap_freq h.one hk'
  have hp := cap_pos hB hk'
  have hq := h.bound.2.trans hr
  obtain ⟨P,ho,hn,hd,hs⟩ := h.disk k hk'
  obtain ⟨Q,hi⟩ := exists_incoming (thermal_speed e ht) ht k
  have hw := exteriorSpectrum_physical e
  rw [show horizonScale e = t by unfold horizonScale; rw [h.core.scale]; field_simp] at hw
  have ha := lt_mul_of_one_lt_right ht h.wall_gt
  let M := P.M (t*ρ)
  have he : Projected e t k ρ (exteriorSpectrum e k) (N k) M := by
    rw [hn,hw.eq_wave (thermal_speed e ht) ht hk' ho hi ha]
    exact project ho hi ht hk' h.wall_gt
  have hδ : δ/C ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.drift.1 hc.le,(div_le_one hc).mpr h.drift.2⟩
  have h₀ : C*k^2*t^2 ≤ cap B k^3*t^2 := by
    rw [show cap B k^3 = cap B k * cap B k^2 by ring]
    gcongr
  refine ⟨M,he,⟨?_,(hd.bounded hk.1).trans hq,
    (hd.density hk).trans (by gcongr)⟩,fun h => ?_⟩
  · apply h.prepare ⟨hk',hu⟩ hr (by unfold cap; gcongr; exact hk.2) hδ
    apply (hd.centre hk).trans (add_le_add h₀ ?_)
    rw [← mul_div_assoc,le_div_iff₀ hc]
    have h₁ : k*C ≤ cap B k := by
      unfold cap
      linarith only [mul_le_mul_of_nonneg_left h.bound.2 hk'.le,hB]
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg ht.le h.drift.1)]
  unfold M
  linarith only [h₀,hs h hk]

end Sample

def linear (e : Exterior) (t ρ π₀ : ℝ) :=
  first (startTime ρ π₀ t e) (speed e t (path ρ π₀ t e))

def afterPole (e : Exterior) (t ρ π₀ b : ℝ) (N : ℝ → ℝ) (k : ℝ) :=
  net e t ρ π₀ N k - (Ioo 0 (b*√t)).indicator
    (fun z => (exteriorSpectrum e z - N z)*HawkingRadiation.weight z) k

namespace Sample
variable {e : Exterior} {t ρ π₀ b C δ B k : ℝ} {N : ℝ → ℝ} {signed : Prop}
    (h : Sample e t ρ π₀ b C δ B N signed)
include h

theorem linear_nonneg : 0 ≤ linear e t ρ π₀ := first_nonneg h.core

theorem tiny (hk : k ∈ Ioo 0 (b*√t)) :
    |exteriorSpectrum e k - N k| ≤ 15000*B^22*pole t k*N k := by
  obtain ⟨P,ho,hn,hd,_⟩ := h.disk k hk.1
  have ht := h.core.pos
  obtain ⟨Q,hi⟩ := exists_incoming (thermal_speed e ht) ht k
  have hw := exteriorSpectrum_physical e
  rw [show horizonScale e = t by unfold horizonScale; rw [h.core.scale]; field_simp] at hw
  rw [hn,hw.eq_wave (thermal_speed e ht) ht hk.1 ho hi (lt_mul_of_one_lt_right ht h.wall_gt)]
  exact low_point hi ho (h.zero ⟨hk.1,hk.2.le.trans h.narrow⟩) (hk.2.le.trans h.narrow)
    h.bound.2 (hd.tiny hk.2)

theorem low_bound (hk : k ∈ Ioo 0 (b*√t)) :
    |afterPole e t ρ π₀ b N k| ≤ envelope B k*t^2 := by
  have ht := h.core.pos
  have hp := h.pos
  have hk' := hk.1
  have hb := h.cutoff.1
  have hi := (h.zero ⟨hk',hk.2.le.trans h.narrow⟩).whole_bound
  have hK : phaseCost ρ π₀ t k e ∈ Icc 0 (21*B^10*t) := hi
  rw [afterPole,indicator_of_mem hk,net,
    show (exteriorSpectrum e k-N k-phaseCost ρ π₀ t k e)*HawkingRadiation.weight k -
      (exteriorSpectrum e k-N k)*HawkingRadiation.weight k =
      -(phaseCost ρ π₀ t k e*HawkingRadiation.weight k) by ring,abs_neg,abs_mul,
      abs_of_nonneg hK.1,abs_of_pos (weight_pos hk'),envelope,mul_right_comm _ _ (t^2)]
  apply mul_le_mul_of_nonneg_right _ (weight_pos hk').le
  have hz : k^2 ≤ B^2*t := by
    have hh := pow_le_pow_left₀ hk'.le (hk.2.le.trans
      (mul_le_mul_of_nonneg_right h.cutoff.2 (sqrt_nonneg t))) 2
    rwa [mul_pow,sq_sqrt ht.le] at hh
  have hh : B^10*t ≤ cap B k^40*(1/k^2)*t^2 := by
    have he := (pow_le_pow_right₀ h.one (by norm_num : 12 ≤ 40)).trans
      (pow_le_pow_left₀ hp.le (cap_ge hp.le hk') 40)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ B^10 by positivity),
      mul_le_mul_of_nonneg_right he ht.le]
  unfold majorant
  have := cap_pos hp hk'
  linarith only [hK.2,hh,show 0 ≤ cap B k^40*t^2 by positivity,
    show 0 ≤ cap B k^40*(1/k^2)*t^2 by positivity,
    show 0 ≤ B^5*exp (k/3)*t^2 by positivity]

theorem high_bound (hk : 6*scaleLog t < k) :
    |afterPole e t ρ π₀ b N k| ≤ envelope B k*t^2 := by
  have hk' : 0 < k := by linarith only [hk,h.log]
  have hb : b*√t ≤ k := by linarith only [h.narrow,hk,h.log]
  obtain ⟨P,ho,hn,hd,_⟩ := h.disk k hk'
  have ht := h.core.pos
  have hp := h.pos
  obtain ⟨Q,hi⟩ := exists_incoming (thermal_speed e ht) ht k
  have hw := exteriorSpectrum_physical e
  rw [show horizonScale e = t by unfold horizonScale; rw [h.core.scale]; field_simp] at hw
  have hN := (hd.bounded hb).trans h.bound.2
  rw [hn] at hN
  have hv := high_point hi ho h.core h.wall hk' hN h.limit
  rw [afterPole,indicator_of_notMem (show k ∉ Ioo 0 (b*√t) from fun hx => hx.2.not_ge hb),
    sub_zero,net,abs_mul,abs_of_pos (weight_pos hk'),hn,
    hw.eq_wave (thermal_speed e ht) ht hk' ho hi (lt_mul_of_one_lt_right ht h.wall_gt),
    envelope,mul_right_comm _ _ (t^2)]
  apply mul_le_mul_of_nonneg_right _ (weight_pos hk').le
  linarith only [hv,mul_le_mul_of_nonneg_left (high_exp ht hk.le) (show 0 ≤ B^5 by positivity),
    mul_nonneg (majorant_pos _ (cap_pos hp hk') hk').le (sq_nonneg t)]

omit h in
theorem decomposition (hk : k ∈ band b t) :
    afterPole e t ρ π₀ b N k =
      powerError e t (startTime ρ π₀ t e) ρ π₀ k (exteriorSpectrum e k) (N k) (path ρ π₀ t e) *
      HawkingRadiation.weight k := by
  rw [afterPole,indicator_of_notMem (show k ∉ Ioo 0 (b*√t) from fun hx => hx.2.not_ge hk.1),sub_zero]
  rfl

omit h in
theorem middle (hk : 0 < k) : k ∈ Ioo 0 (b*√t) ∨ k ∈ band b t ∨ 6*scaleLog t < k := by
  rcases lt_or_ge k (b*√t) with hx|hx
  · exact .inl ⟨hk,hx⟩
  rcases le_or_gt k (6*scaleLog t) with hy|hy
  · exact .inr (.inl ⟨hx,hy⟩)
  exact .inr (.inr hy)

theorem bound_error (hk : 0 < k) :
    |afterPole e t ρ π₀ b N k| ≤
      envelope B k*(t^2+t*(t+δ/C)*linear e t ρ π₀) := by
  have ht := h.core.pos
  have hd := div_nonneg h.drift.1 h.Cpos.le
  have hf := h.linear_nonneg
  have hz : envelope B k*t^2 ≤ envelope B k*(t^2+t*(t+δ/C)*linear e t ρ π₀) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (envelope_pos h.pos hk).le
  rcases middle (b := b) (t := t) hk with h₁|h₂|h₃
  · exact (h.low_bound h₁).trans hz
  · obtain ⟨_,_,hh,_⟩ := h.on_band h₂
    rw [decomposition h₂,abs_mul,abs_of_pos (weight_pos hk),envelope,mul_right_comm _ (HawkingRadiation.weight k)]
    have hp := h.pos
    apply mul_le_mul_of_nonneg_right _ (weight_pos hk).le
    exact hh.bound.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  exact (h.high_bound h₃).trans hz

end Sample

theorem Sample.lower_error {e : Exterior} {t ρ b C δ B k : ℝ} {N : ℝ → ℝ}
    (h : Sample e t ρ 0 b C δ B N True) (hk : 0 < k) :
    -(envelope B k*t^2) ≤ afterPole e t ρ 0 b N k := by
  rcases Sample.middle (b := b) (t := t) hk with h₁|h₂|h₃
  · exact (abs_le.mp (h.low_bound h₁)).1
  · obtain ⟨_,_,hh,hf⟩ := h.on_band h₂
    have hp := h.pos
    have hw := weight_pos hk
    rw [Sample.decomposition h₂,envelope,mul_right_comm _ (HawkingRadiation.weight k),← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_neg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg t))).trans
      (hh.lower (hf trivial))) hw.le
  exact (abs_le.mp (h.high_bound h₃)).1

def paidPole (e : Exterior) (t b : ℝ) (N : ℝ → ℝ) :=
  ∫ k in Ioo 0 (b*√t), (exteriorSpectrum e k - N k)*HawkingRadiation.weight k

namespace Sample
variable {e : Exterior} {t ρ π₀ b C δ B : ℝ} {N : ℝ → ℝ} {signed : Prop}
    (h : Sample e t ρ π₀ b C δ B N signed)
include h

theorem pole_bound : |paidPole e t b N| ≤ 15000*B^22*low b t N := by
  have ht := h.core.pos
  have hm : Measurable (pole t) := by unfold pole; fun_prop
  have hi : IntegrableOn (fun k => pole t k * (N k * HawkingRadiation.weight k)) (Ioi 0) := by
    refine h.finite.bdd_mul hm.aestronglyMeasurable (c := t+1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hg : 0 ≤ pole t k := add_nonneg ht.le (le_min zero_le_one (by positivity))
    rw [norm_of_nonneg hg]
    exact add_le_add le_rfl (min_le_left _ _)
  rw [paidPole,← Real.norm_eq_abs,low,← setIntegral_congr_set Ioo_ae_eq_Ioc,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi.mono_set Ioo_subset_Ioi_self).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with k hk
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk.1)]
  exact (mul_le_mul_of_nonneg_right (h.tiny hk) (weight_pos hk.1).le).trans_eq (by ring)

theorem identity :
    IntegrableOn (afterPole e t ρ π₀ b N) (Ioi 0) ∧
    (∫ k in Ioi 0, afterPole e t ρ π₀ b N k) = discrepancy e t ρ π₀ N - paidPole e t b N := by
  let f (k : ℝ) := (exteriorSpectrum e k - N k)*HawkingRadiation.weight k
  let J := Ioo 0 (b*√t)
  have hi : IntegrableOn f (Ioi 0) := by
    unfold f
    simp_rw [sub_mul]
    exact Integrable.sub (exteriorSpectrum_integrable _) h.finite
  have hh : IntegrableOn (J.indicator f) (Ioi 0) := hi.indicator measurableSet_Ioo
  obtain ⟨h₁,h₂⟩ := average_error h.core h.wall h.finite
  refine ⟨h₁.sub hh,?_⟩
  change (∫ k in Ioi 0, net e t ρ π₀ N k - J.indicator f k) = _
  rw [integral_sub h₁ hh,h₂,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self]
  rfl

end Sample

end HawkingRadiation.Inner
