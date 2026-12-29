import HawkingRadiation.InnerAverage

/-! # The low frequency pole and the true transmitted power -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

variable {e : Exterior} {t u k ρ π₀ q x N C b δ : ℝ} {r : ℝ → ℝ}
  {P Q : Solution (thermal e t) k (Ioi t)}

theorem small_loss (hi : Incoming Q) (h : Setup e t u k ρ π₀ 0 q 1 r) :
    1-Complex.normSq (Q.field (t*ρ)) ≤ 14000*q^18*t := by
  have ht := h.core.pos
  have hp := h.pos
  have hρ : 1 < ρ := by linarith only [h.wall]
  let w := adjoint Q hi ht hρ 0
  have hl : Tendsto w.E (𝓝[>] 1) (𝓝 (Complex.normSq (Q.field (t*ρ)))) := by
    simpa [endpoint] using row_limit Q hi ht hρ 0
  have he := h.balance w hl
  have hh : w.E ρ = 1 := by simp [w.start]
  rw [hh] at he
  have hf : first u (speed e t r) ≤ 2 := by
    linarith only [first_bound h.core zero_lt_one,h.cost,h.small]
  have hw : |w.shiftError u r (speed e t r) (0-k*t*π₀)| ≤ 40*q^3*(2*q^3*t)*2 := by
    apply (h.shift_bound w).trans
    have := first_nonneg h.core
    gcongr; exact h.drift
  have hb := h.whole_bound.2
  unfold whole at hb
  have hq := mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^18*t by positivity)
  have hu : 308*q^18*t^2*(t+1) ≤ 308*q^18*t^2*2 :=
    mul_le_mul_of_nonneg_left (by linarith only [h.cold]) (by positivity)
  linarith only [he,(abs_le.mp hw).2,(abs_le.mp (h.main_bound w)).2,
    (abs_le.mp (h.edge_error w)).2,hb,hq,hu,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 10 ≤ 18)) ht.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 18)) ht.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 15 ≤ 18)) (sq_nonneg t),
    show 0 ≤ q^18*t by positivity]

private theorem norm_error {z v M : ℂ} (h : Contractive z v) (hm : ‖M‖ ≤ 1) :
    |Complex.normSq (z + M*v)-Complex.normSq z| ≤ 3*‖M‖ := by
  have hv := h.rows.2
  have hz := h.rows.1
  rw [Complex.normSq_eq_norm_sq] at hz hv
  have hh : ‖M*v‖ ≤ ‖M‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith)
  have hg := abs_norm_sub_norm_le (z+M*v) z
  rw [add_sub_cancel_left] at hg
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,sq_sub_sq,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z+M*v‖+‖z‖)]
  exact mul_le_mul (by nlinarith [norm_add_le z (M*v)]) (hg.trans hh) (abs_nonneg _) (by norm_num)

theorem low_point (hi : Incoming Q) (ho : Outgoing P)
    (h : Setup e t u k ρ π₀ 0 q 1 r) (hk : k ≤ 1) (hc' : C ≤ q)
    (hd : |(P.M (t*ρ)).re| + |(P.M (t*ρ)).im| ≤ C*(k*t + t^4/k^2)) :
    |P.D Q (t*ρ)-P.N (t*ρ)| ≤
      15000*q^22*pole t k*P.N (t*ρ) := by
  have ht := h.core.pos
  have hp := h.pos
  have hk' := h.freq.1
  have hρ : 1 < ρ := by linarith only [h.wall]
  have hρ' := zero_lt_one.trans hρ
  have ha := lt_mul_of_one_lt_right ht hρ
  let p := project ho hi ht hk' hρ
  have hn := ho.N_pos ht.le hk' ha
  have hd' : P.D Q (t*ρ) ≤ q^4*P.N (t*ρ) :=
    (p.upper hρ).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ'.le h.limit 4) hn.le)
  have hr : 0 < P.D Q (t*ρ) := p.formula.symm ▸ div_pos hn (p.d_pos hρ)
  have hh : t ≤ pole t k := le_add_of_nonneg_right (le_min zero_le_one (by positivity))
  have hg : 0 < pole t k := ht.trans_le hh
  have hw : 1 ≤ q*pole t k ∨ ‖P.M (t*ρ)‖ ≤ q*pole t k := by
    rcases le_total 1 (t^4/k^2) with hz|hz
    · left
      apply one_le_mul_of_one_le_of_one_le h.one
      rw [pole,min_eq_left hz]
      linarith
    right
    rw [pole,min_eq_right hz]
    exact (P.M _).norm_le_abs_re_add_abs_im.trans
      (hd.trans (mul_le_mul hc' (add_le_add (mul_le_of_le_one_left ht.le hk) le_rfl)
        (by positivity) hp.le))
  by_cases hb : 1 ≤ q*pole t k
  · have hq : q^4 ≤ q^22*pole t k := by
      have hh' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 5 ≤ 22)) hg.le
      linarith only [hh',mul_le_mul_of_nonneg_left hb (show 0 ≤ q^4 by positivity)]
    rw [abs_le]
    constructor <;> linarith only [hr,hn,hd',mul_le_mul_of_nonneg_right hq hn.le,
      mul_le_mul_of_nonneg_right (one_le_pow₀ h.one (n := 4)) hn.le,
      show 0 ≤ q^22*pole t k*P.N (t*ρ) by positivity]
  have hm := hw.resolve_left hb
  have hf := hi.contracts ht ha
  have hx : |p.d-Complex.normSq (Q.field (t*ρ))| ≤ 3*‖P.M (t*ρ)‖ :=
    norm_error hf (hm.trans (not_le.mp hb).le)
  have he : |1-p.d| ≤ 15000*q^18*pole t k := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,hf.rows.1,hm,small_loss hi h,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ q^18 by positivity),
      mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by norm_num : (18:ℕ) ≠ 0)) hg.le,
      show 0 ≤ q^18*pole t k by positivity]
  have hx' := (eq_div_iff (p.d_pos hρ).ne').mp p.formula
  rw [show P.D Q (t*ρ) - P.N (t*ρ) = P.D Q (t*ρ)*(1-p.d) by linarith only [hx'],
    abs_mul,abs_of_pos hr]
  exact (mul_le_mul hd' he (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem phase_cost_bound (h : Core e t (startTime ρ π₀ t e) (path ρ π₀ t e))
    (hρ : 60 ≤ ρ) (hk : 0 < k) : phaseCost ρ π₀ t k e ∈ Icc 0 (5*ρ^4) := by
  let r := path ρ π₀ t e
  let u := startTime ρ π₀ t e
  have hp : (0:ℝ) < 101/100 := by norm_num
  have hr : 101/100 ≤ ρ := by linarith
  have hρ' := hp.trans_le hr
  have hx : 1 ≤ ρ := by linarith
  have h₀ (x s : ℝ) (hx : x ∈ Ioc 1 ρ) : phase k x s ∈ Icc 0 (4*ρ^3) := by
    have := zero_lt_one.trans hx.1
    unfold phase
    refine ⟨by positivity,?_⟩
    exact (mul_le_of_le_one_right (by positivity) (sin_sq_le_one _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le hx.2 3) (by norm_num))
  have h₁ : K u k r (speed e t r) ≤ ρ^4 := by
    have hi := h.exact_mass le_rfl
    refine (setIntegral_mono_on (K_integrable h hk) (hi.1.const_mul (4*ρ^3))
      measurableSet_Ioi ?_).trans ?_
    · intro s hs
      exact mul_le_mul_of_nonneg_right
        (h₀ _ _ (Ioc_subset_Ioc_right hr (h.region _ (le_of_lt hs)))).2
        (h.speed_pos (le_of_lt hs)).le
    rw [integral_const_mul,← Density.tail,hi.2,h.top]
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ ρ^3 by positivity),show 0 ≤ ρ^3 by positivity]
  have h₂ : edge ρ t k (harmonic ρ π₀ e) ∈ Icc 0 (4*ρ^4) := by
    constructor
    · exact setIntegral_nonneg measurableSet_Ioc fun x h =>
        (h₀ _ _ ⟨by linarith [h.1],h.2⟩).1
    refine (setIntegral_mono_on (edge_integrable (harmonic_cont e π₀ hρ) t k)
      (integrableOn_const (C := 4*ρ^3) measure_Ioc_lt_top.ne) measurableSet_Ioc
      (fun x hh => (h₀ _ _ ⟨by linarith [hh.1],hh.2⟩).2)).trans ?_
    rw [setIntegral_const,Real.volume_real_Ioc_of_le hr,smul_eq_mul]
    linarith only [show 0 ≤ ρ^3 by positivity]
  exact ⟨add_nonneg (K_bounds h (q := 1+k) ⟨hk,by linarith⟩ (by linarith)).1 h₂.1,
    (add_le_add h₁ h₂.2).trans_eq (by ring)⟩

theorem high_point (hi : Incoming Q) (ho : Outgoing P)
    (h : Core e t (startTime ρ π₀ t e) (path ρ π₀ t e))
    (hρ : 60 ≤ ρ) (hk : 0 < k) (hn : P.N (t*ρ) ≤ q) (hq : ρ ≤ q) :
    |P.D Q (t*ρ) - P.N (t*ρ) - phaseCost ρ π₀ t k e| ≤ 7*q^5 := by
  have hρ' : 1 < ρ := by linarith
  have hp := zero_lt_one.trans hρ'
  have hu := hρ'.le.trans hq
  let p := project ho hi h.pos hk hρ'
  have hr : 0 < P.D Q (t*ρ) := p.formula.symm ▸ div_pos p.pos (p.d_pos hρ')
  have hd := (p.upper hρ').trans (mul_le_mul (pow_le_pow_left₀ hp.le hq 4) hn p.pos.le (by positivity))
  have hw := phase_cost_bound h hρ hk
  rw [abs_le]
  constructor <;> linarith only [hr,hd,p.pos,hn,hw.1,hw.2,pow_le_pow_left₀ hp.le hq 4,
    pow_le_pow_right₀ hu (by norm_num : 4 ≤ 5),le_self_pow₀ hu (by norm_num : (5:ℕ) ≠ 0),
    show 0 ≤ q^5 by positivity]

end HawkingRadiation.Inner
