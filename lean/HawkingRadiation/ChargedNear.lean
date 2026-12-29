import HawkingRadiation.ChargedPhase

/-! # A regularized majorant for the physical charged core -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut ReferenceWave.Inner

variable {e : Exterior} {k t α δ r s N D ρ : ℝ}

theorem radius (h : CoreData e t α δ ρ) (hs : start δ ≤ s) :
    rad δ s-1 ≤ (1/α)*(t/s) ∧
    |rad δ s-1-1/e.A 1*(t/s)| ≤ 4*π*(1/α)*(t/s)*s := by
  have hv := h.start_pos.trans_le hs
  have ht := h.time
  have ha := h.positive
  have hx := e.A_pos (r := 1) le_rfl
  have hd := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  have he : rad δ s-1 = factor s*(1/e.A 1)*(t/s) := by
    rw [rad,add_sub_cancel_left,factor]
    field_simp
    exact h.charge_eq
  constructor
  · exact ((le_div_iff₀ hv).mpr (h.rad_bound hs)).trans_eq (by ring)
  · rw [he,show factor s*(1/e.A 1)*(t/s)-1/e.A 1*(t/s) =
      (factor s-1)*(1/e.A 1)*(t/s) by ring,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < t/s),
      abs_of_pos (by positivity : 0 < 1/e.A 1)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (factor_mem hv).2.2
      (one_div_le_one_div_of_le ha h.floor) (by positivity) (by positivity))
      (show 0 ≤ t/s by positivity)).trans_eq (by ring)

private theorem local_error {z q b L R U u v p y : ℝ} (hk : 0 < k) (hs : 0 < s) (hs' : s ≤ 1)
    (hz : 0 < z) (hq : 0 < q) (hb : |y| ≤ b) (hL : 0 ≤ L)
    (hR : R ∈ Ioc (1:ℝ) 2) (hr : R-1 ≤ q*z) (hp : |R-1-p*z| ≤ 4*π*q*z*s)
    (hu : |u| ≤ U) (hv : |v| ≤ k) (hv' : |v-k| ≤ k^2*s)
    (hshift : |u-v-k*y*z| ≤ L*z*s) :
    |R^3*u^2-v^2-k^2*(3*p+2*y)*z| ≤
      fast q b U L k*z^2 + slow q b U L k*z*s := by
  have hb' := (abs_nonneg _).trans hb
  have hu' := (abs_nonneg _).trans hu
  have h₀ : |u-v| ≤ (L+k*b)*z := by
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hshift
    rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos hz] at hh
    linarith only [hh,mul_le_of_le_one_right (show 0 ≤ L*z by positivity) hs',
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk.le) hz.le]
  have h₁ : |u^2-k^2| ≤ ((L+k*b)*z+k^2*s)*(U+k) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul ((abs_sub_le u v k).trans (add_le_add h₀ hv'))
      ((abs_add_le ..).trans (by rw [abs_of_pos hk]; exact add_le_add_left hu k))
      (abs_nonneg _) (by positivity)
  have h₂ : |(R-1)^2*(R+2)*u^2| ≤ (q*z)^2*4*U^2 := by
    have hr' := hR.1
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hr'.le) hr 2)
      (by linarith [hR.2]) (by positivity) (sq_nonneg _))
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2)
      (sq_nonneg _) (by positivity)
  have h₃ : |3*(R-1)*(u^2-k^2)| ≤ 3*(q*z)*(((L+k*b)*z+k^2*s)*(U+k)) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (sub_nonneg.mpr hR.1.le))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) h₁
      (abs_nonneg _) (by positivity)
  have h₄ : |3*k^2*(R-1-p*z)| ≤ 3*k^2*(4*π*q*z*s) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*k^2)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have h₅ : |(u-v-k*y*z)*(u+v)| ≤ L*z*s*(U+k) := by
    rw [abs_mul]
    exact mul_le_mul hshift ((abs_add_le ..).trans (add_le_add hu hv))
      (abs_nonneg _) (by positivity)
  have h₆ : |k*y*z*(u+v-2*k)| ≤ k*b*z*((L+k*b)*z+2*k^2*s) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hk,abs_of_pos hz,
      show u+v-2*k = (u-v)+2*(v-k) by ring]
    refine mul_le_mul (by gcongr) ((abs_add_le ..).trans (add_le_add h₀ ?_))
      (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [show R^3*u^2-v^2-k^2*(3*p+2*y)*z =
    (R-1)^2*(R+2)*u^2 + 3*(R-1)*(u^2-k^2) + 3*k^2*(R-1-p*z)
      + (u-v-k*y*z)*(u+v) + k*y*z*(u+v-2*k) by ring]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add h₂ h₃)) h₄)) h₅)) h₆).trans_eq ?_)
  unfold fast slow
  ring

theorem near (w : Probe e t k D N) (h : CoreData e t α δ ρ) (hk : 0 < k)
    (hc : k*t ≤ ρ/144) (hs : start δ ≤ s) (hs' : s ≤ 1) :
    |w.dissipation δ s - leading (e.A 1) k s - drift (e.A 1) (shift e t δ) k * (t/s)| ≤
      c₂ α k*(t/s)^2 + c₁ α k*t := by
  have ht := h.time
  have hp := h.start_pos.trans_le hs
  have ha := h.positive
  have hx := ha.trans_le h.floor
  have hq := one_div_le_one_div_of_le ha h.floor
  have hl : 0 ≤ phaseC α := by unfold phaseC coreC middleC; positivity
  have hu : 0 ≤ coreC α := by unfold coreC middleC; positivity
  let u := w.B (rad δ s)/s
  let v := sin (k*s)/s
  have hv : |v| ≤ k := by
    rw [show v = _ from rfl,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact abs_sin_le_abs.trans_eq (abs_of_pos (mul_pos hk hp))
  have hv' : |v-k| ≤ k^2*s := by
    rw [show v-k = (sin (k*s)-k*s)/s by unfold v; field_simp,abs_div,abs_of_pos hp,
      div_le_iff₀ hp]
    exact (Outer.sin_linear (mul_pos hk hp).le).trans_eq (by ring)
  have hu' : |u| ≤ coreC α*k := by
    unfold u
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact w.core_linear h hk hc hs
  have hshift : |u-v-k*shift e t δ*(t/s)| ≤ phaseC α*k^2*(t/s)*s := by
    rw [show u-v-k*shift e t δ*(t/s) =
        (w.B (rad δ s)-sin (k*s)-k*t*shift e t δ)/s by unfold u v; ring,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (w.shifted_phase h hk hc hs).trans_eq (by field_simp)
  have hr := radius h hs
  have hh := local_error hk hp hs' (div_pos ht hp) (one_div_pos.mpr ha)
    h.shift_bound (mul_nonneg hl (sq_nonneg k)) (h.region hs) hr.1 hr.2 hu' hv hv' hshift
  have hw := W_scaled hp
  have h₁ := mul_le_mul hw.2.1 hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
  conv_lhs at h₁ => lhs; rw [← abs_of_nonneg hw.1]
  rw [← abs_mul] at h₁
  have h₂ := mul_le_mul hw.2.2 (drift_bound ha h.floor h.shift_bound k)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (div_pos ht hp).le
  conv_lhs at h₃ => rhs; rw [← abs_of_pos (div_pos ht hp)]
  rw [← abs_mul] at h₃
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
    h₁ (abs_nonneg _) (by positivity)
  conv_lhs at h₄ => lhs; rw [← abs_of_nonneg (by positivity : 0 ≤ 4*(1/e.A 1))]
  rw [← abs_mul] at h₄
  have he := (abs_add_le ..).trans (add_le_add h₄ h₃)
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · congr 1
    unfold u v AtCut.dissipation leading drift Finite.bMinus Finite.cMinus
    field_simp
    ring
  · unfold c₂ c₁ c₀
    field_simp
    ring

theorem far (w : Probe e t k D N) (h : CoreData e t α δ ρ) (hk : 0 < k)
    (hc : k*t ≤ ρ/144) (hs : start δ ≤ s) (hs' : 1 ≤ s) :
    |w.dissipation δ s - leading (e.A 1) k s| ≤ farC α k*t/s^2 := by
  have ht := h.time
  have hp := h.start_pos.trans_le hs
  have ha := h.positive
  have hx := ha.trans_le h.floor
  have hw := Density.W_pos hp
  have hl : 0 ≤ phaseC α := by unfold phaseC coreC middleC; positivity
  have hr := h.region hs
  have hr' := zero_lt_one.trans hr.1
  have hu := (w.bounds h hk hc (r := rad δ s) ⟨hr.1,by linarith [hr.2]⟩).2.1
  have hv : |w.B (rad δ s)-sin (k*s)| ≤ (phaseC α*k^2+k*(14/α))*t*s := by
    have hh := (abs_sub_abs_le_abs_sub _ _).trans (w.shifted_phase h hk hc hs)
    rw [abs_mul,abs_of_pos (mul_pos hk ht)] at hh
    have he := (mul_le_mul_of_nonneg_left h.shift_bound (mul_pos hk ht).le).trans
      (le_mul_of_one_le_right (by positivity) hs')
    linarith only [hh,he]
  have h₁ : |rad δ s^3-1| ≤ 7*(1/α)*t*s := by
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.1.le))]
    have hh := (radius h hs).1.trans (mul_le_mul_of_nonneg_left
      ((div_le_self ht.le hs').trans (le_mul_of_one_le_right ht.le hs')) (by positivity))
    have hg : rad δ s^2+rad δ s+1 ≤ 7 := by nlinarith [hr.2]
    linarith only [hh,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hr.1.le)]
  have h₂ : |rad δ s^3*w.B (rad δ s)^2 - sin (k*s)^2| ≤
      (28*(1/α)+3*(phaseC α*k^2+k*(14/α)))*t*s := by
    rw [show rad δ s^3*w.B (rad δ s)^2 - sin (k*s)^2 =
      (rad δ s^3-1)*w.B (rad δ s)^2 +
      (w.B (rad δ s)+sin (k*s))*(w.B (rad δ s)-sin (k*s)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_pow]
    have he := mul_le_mul h₁ (pow_le_pow_left₀ (abs_nonneg _) hu 2)
      (sq_nonneg _) (by positivity)
    have hh := mul_le_mul ((abs_add_le ..).trans (add_le_add hu (abs_sin_le_one (k*s))))
      hv (abs_nonneg _) (by norm_num)
    exact (add_le_add he hh).trans_eq (by ring)
  rw [AtCut.dissipation,leading,show
    4*rad δ s^3*w.B (rad δ s)^2*W s/e.A 1-4*sin (k*s)^2*W s/e.A 1 =
    4*(1/e.A 1)*(rad δ s^3*w.B (rad δ s)^2-sin (k*s)^2)*W s by ring,
    abs_mul,abs_mul,abs_of_pos hw,abs_of_pos (by positivity : 0 < 4*(1/e.A 1))]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le ha h.floor) (by norm_num : (0:ℝ) ≤ 4))
    h₂ (abs_nonneg _) (by positivity)) (W_far hs') hw.le (by positivity)).trans_eq
    (by unfold farC; field_simp)

private theorem near_integral {F G : ℝ → ℝ} {a L M c : ℝ} (ht : 0 < t)
    (ha : t/2 ≤ a) (ha' : a ≤ 1) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hi : IntegrableOn F (Ioi a)) (hj : IntegrableOn G (Ioi a))
    (hh : ∀ s ∈ Icc a 1, |F s-G s-c*(t/s)| ≤ L*(t/s)^2+M*t) :
    |(∫ s in a..1, F s-G s)-c*t*log (1/a)| ≤ (2*L+M)*t := by
  have hp := (half_pos ht).trans_le ha
  have hc : ContinuousOn (fun s => L*(t/s)^2+M*t) (Icc a 1) := by
    intro x hx
    have hx' := hp.trans_le hx.1
    fun_prop (disch := positivity)
  have he := hc.intervalIntegrable_of_Icc ha' (μ := volume)
  have hd : IntervalIntegrable (fun x => c*t*x⁻¹) volume a 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha'
    intro x hx
    have hx' := hp.trans_le hx.1
    fun_prop (disch := positivity)
  have hu : 0 ∉ uIcc a 1 := by rw [uIcc_of_le ha']; exact fun hx => hp.not_ge hx.1
  have hf : IntervalIntegrable (fun s => F s-G s) volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha').mpr
      ((hi.sub hj).mono_set Ioc_subset_Ioi_self)
  rw [← integral_inv hu,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hf hd,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ha').trans
    ((intervalIntegral.integral_mono_on ha' (hf.sub hd).norm he ?_).trans ?_)
  · intro x hx
    rw [Real.norm_eq_abs, mul_assoc c,← div_eq_mul_inv]
    exact hh x hx
  · have hx : (∫ s in a..1, L*(t/s)^2+M*t) =
        (-L*t^2/1+M*t*1)-(-L*t^2/a+M*t*a) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -L*t^2/s+M*t*s) ?_ he
      intro x hx
      rw [uIcc_of_le ha'] at hx
      apply (((hasDerivAt_const x (-L*t^2)).fun_div (hasDerivAt_id' x)
        (hp.trans_le hx.1).ne').fun_add ((hasDerivAt_id' x).const_mul (M*t))).congr_deriv
      ring
    rw [hx,div_one]
    have hv : L*t^2/a ≤ 2*L*t :=
      (div_le_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*L*t by positivity)])
    simp only [div_eq_mul_inv] at hv ⊢
    linarith only [hv,show 0 ≤ L*t^2 by positivity,show 0 ≤ M*t*a by positivity]

private theorem far_integral {F G : ℝ → ℝ} {L : ℝ}
    (hh : ∀ s, 1 ≤ s → |F s-G s| ≤ L/s^2) :
    |∫ s in Ioi (1:ℝ), F s-G s| ≤ L := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul L
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hp : (1:ℝ) ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs,Real.rpow_neg (zero_le_one.trans hp),Real.rpow_two,← div_eq_mul_inv]
    exact hh x hp
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num

theorem shift_log (h : CoreData e t α δ ρ) :
    |log (1/start δ) - log (1/t)| ≤ 2+1/α := by
  have ht := h.time
  have hp := h.start_pos
  have ha := h.positive
  rw [log_div one_ne_zero hp.ne',log_div one_ne_zero ht.ne',sub_sub_sub_cancel_left,abs_le]
  have hu := log_le_sub_one_of_pos (div_pos hp ht)
  have hv := log_le_sub_one_of_pos (div_pos ht hp)
  rw [log_div hp.ne' ht.ne'] at hu
  rw [log_div ht.ne' hp.ne'] at hv
  have h₁ : start δ/t ≤ 1/α := by
    rw [div_le_div_iff₀ ht ha,one_mul]
    exact (le_div_iff₀ ha).mp h.start_mem.2
  have h₂ : t/start δ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [h.start_mem.1])
  constructor <;> linarith [show 0 ≤ 1/α by positivity]

theorem integrated (w : Probe e t k D N) (h : CoreData e t α δ ρ) (hk : 0 < k)
    (hc : k*t ≤ ρ/144) (ht' : t ≤ α) :
    |(∫ s in Ioi (start δ), w.dissipation δ s) - loss k/e.A 1 -
      drift (e.A 1) (shift e t δ) k * t * log (1/t)| ≤ integratedC α k * t := by
  have ht := h.time
  have hp := h.start_pos
  have ha := h.positive
  have hA := ha.trans_le h.floor
  have hu := h.start_mem.2.trans ((div_le_one ha).mpr ht')
  have hf := (w.identity h).1
  have hi := leading_integrable hk hA
  have hg := hi.mono_set (Ioi_subset_Ioi hp.le)
  have h₀ : |(∫ s in Ioi 0, leading (e.A 1) k s) -
      ∫ s in Ioi (start δ), leading (e.A 1) k s| ≤ 20*k^2*(1/α)^2*t := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi hi hp.le,
      intervalIntegral.integral_of_le hp.le,← Real.norm_eq_abs]
    have hh := norm_setIntegral_le_of_norm_le_const
      (show volume (Ioc 0 (start δ)) < ⊤ by rw [Real.volume_Ioc]; finiteness)
      (f := leading (e.A 1) k) (C := 20*k^2/e.A 1) (fun _ hx => by
        rw [Real.norm_eq_abs]
        exact leading_bound hk hA hx.1)
    rw [Real.volume_real_Ioc,sub_zero,max_eq_left hp.le] at hh
    exact hh.trans ((mul_le_mul (div_le_div_of_nonneg_left (by positivity) ha h.floor)
      h.start_mem.2 hp.le (by positivity)).trans_eq (by ring))
  have hl : 0 ≤ c₂ α k := by unfold c₂ fast phaseC coreC middleC; positivity
  have hm : 0 ≤ c₁ α k := by unfold c₁ slow phaseC coreC middleC; positivity
  have h₁ := near_integral ht h.start_mem.1 hu hl hm hf hg (c := drift (e.A 1) (shift e t δ) k)
    (fun _ hx => near w h hk hc hx.1 hx.2)
  have h₂ := far_integral (F := w.dissipation δ) (G := leading (e.A 1) k) (L := farC α k*t)
    (fun _ hx => far w h hk hc (hu.trans hx) hx)
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right (drift_bound ha h.floor h.shift_bound k)
    ht.le) (shift_log h) (abs_nonneg _) (by unfold c₀; positivity)
  conv_lhs at h₃ => lhs; rhs; rw [← abs_of_pos ht]
  rw [← abs_mul,← abs_mul] at h₃
  have hj : IntegrableOn (fun s => w.dissipation δ s-leading (e.A 1) k s)
      (Ioi (start δ)) := hf.sub hg
  rw [leading_integral] at h₀
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hj hu,integral_sub hf hg] at h₁
  rw [integratedC,abs_le]
  constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2]

theorem denom (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k)
    (hc : k*t ≤ 1/144) (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2) :
    |1-w.d - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      denomC α k * t^2 := by
  have ht := h.time
  have hu := mul_le_mul_of_nonneg_right (integrated w h hk hc ht') ht.le
  conv_lhs at hu => rhs; rw [← abs_of_pos ht]
  rw [← abs_mul,(w.identity h).2,sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at hu
  have hv := w.edge_loss h hk hc
  have hz := w.static_denom h hk hc hN
  rw [denomC,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem large (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k)
    (hc : 1/144 ≤ k*t) (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2) :
    |D-N - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      largeC α k * t^2 := by
  have ht := h.time
  have ha := h.positive
  have hn := w.power h hk hN
  have h₀ : |D-N| ≤ 41474*(144*k)^2*t^2 := by
    have hu := pow_le_pow_left₀ zero_le_one (by linarith : 1 ≤ 144*k*t) 2
    rw [abs_le]
    constructor <;> linarith only [hu,hN.1,hN.2,hn.1,hn.2]
  have h₁ : |t*(loss k/e.A 1)| ≤ (2*π*k/α)*(144*k)*t^2 := by
    have hh : 0 < loss k := by rw [loss_eq hk]; have := Spectrum.b_pos hk; positivity
    have hu : loss k ≤ 2*π*k := by
      rw [loss_eq hk]
      linarith only [mul_lt_mul_of_pos_left (Spectrum.b_lt_half hk) pi_pos]
    have hx := ha.trans_le h.floor
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hu ha h.floor) ht.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (2*π*k/α)*t by positivity)]
  have h₂ : |drift (e.A 1) (shift e t δ) k*t^2*log (1/t)| ≤ c₀ α k*(144*k)*t^2 := by
    have hu : |log (1/t)| ≤ 144*k := by
      have hh := (one_le_div ht).mpr (ht'.trans h.unit)
      rw [abs_of_nonneg (log_nonneg hh)]
      exact (log_le_sub_one_of_pos (by positivity)).trans
        ((sub_le_self _ zero_le_one).trans ((div_le_iff₀ ht).mpr (by linarith)))
    have hp := drift_bound ha h.floor h.shift_bound k
    rw [abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos ht)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hu (abs_nonneg _)
      (by unfold c₀; positivity)).trans_eq (by ring)
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add h₀ h₁)) h₂).trans_eq ?_)
  unfold largeC
  ring


end HawkingRadiation.Charged
