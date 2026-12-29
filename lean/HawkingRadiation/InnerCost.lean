import HawkingRadiation.InnerBudget
import HawkingRadiation.InnerControl

/-! # The uniform O(t) moment bound from the true first spectral slope -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Transfer Density HawkingRadiation.Uniform

section Single
variable {e : Exterior} {t ρ k x N C δ π₀ b : ℝ} {M : ℂ}

private theorem estimate_denom {z v M : ℂ} (h : Contractive z v) (hm : ‖M‖ ≤ 1) :
    Complex.normSq (z + M*v) ≤ Complex.normSq z + 3*‖M‖ := by
  obtain ⟨hz,hv⟩ := h.rows
  rw [Complex.normSq_eq_norm_sq] at hz hv
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have hw : ‖z+M*v‖ ≤ ‖z‖+‖M‖ := (norm_add_le _ _).trans (add_le_add le_rfl (by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg M) (by nlinarith)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hw 2).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (show ‖z‖ ≤ 1 by nlinarith) (norm_nonneg M),
    mul_le_mul_of_nonneg_left hm (norm_nonneg M)]

private theorem lower {d z M : ℝ} (hd : 0 < d) (hz : z ∈ Icc (0:ℝ) 1) (hm : d ≤ z + 3*M)
    (hn : 0 < N) (hn' : N ≤ C) (hM : 0 ≤ M) :
    1-z ≤ N/d - 1 + 2*|N-1| + 3*C*M := by
  have hh : N*(2-d) ≤ N/d := by
    rw [le_div_iff₀ hd]
    linarith only [mul_nonneg hn.le (sq_nonneg (d-1))]
  have hl := mul_le_mul_of_nonneg_left hm hn.le
  have hg := mul_le_mul_of_nonneg_right (neg_le_abs (N-1)) (show 0 ≤ 2-z by linarith [hz.2])
  linarith only [hh,hl,hg,mul_nonneg (abs_nonneg (N-1)) hz.1,mul_le_mul_of_nonneg_right hn' hM]

def impedanceCap (ρ π₀ C : ℝ) :=
  ρ^2 * (2*π₀ + 6*C) + 4*ρ^2*C

theorem impedanceCap_pos (hρ : 1 < ρ) (hπ : 0 ≤ π₀) (hC : 1 ≤ C) :
    0 < impedanceCap ρ π₀ C := by
  have := zero_lt_one.trans hρ
  have := zero_lt_one.trans_le hC
  unfold impedanceCap
  positivity

theorem Disk.small_bound (d : Disk t ρ π₀ k N b C δ M)
    (ht : 0 < t) (ht' : t ≤ 1) (hρ : 1 < ρ) (hπ : 0 ≤ π₀) (hC : 1 ≤ C)
    (hk : k ∈ Ioc (1:ℝ) 2) (hb : k ∈ band b t) (hδ : δ ≤ C)
    (hi : M.im = (k*(t*ρ))^2*N) (hn : 0 < N) :
    ‖M‖ ≤ impedanceCap ρ π₀ C * t := by
  have hk' := zero_lt_one.trans hk.1
  have hC' := zero_lt_one.trans_le hC
  have hρ' := zero_lt_one.trans hρ
  have h₀ : k*t ≤ 2*t := by gcongr; exact hk.2
  have h₁ : k^2*t^2 ≤ 4*t := by
    rw [← mul_pow]
    nlinarith only [pow_le_pow_left₀ (by positivity) h₀ 2,mul_le_mul_of_nonneg_left ht' ht.le]
  have he : |M.re| ≤ ρ^2*(2*π₀ + 6*C)*t := by
    have hu := abs_sub_le (M.re/ρ^2) (k*t*π₀) 0
    rw [sub_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ k*t*π₀),
      abs_div,abs_of_nonneg (sq_nonneg ρ)] at hu
    rw [show ρ^2*(2*π₀+6*C)*t = (2*π₀+6*C)*t * ρ^2 by ring,← div_le_iff₀ (by positivity)]
    linarith only [hu,d.centre hb,mul_le_mul_of_nonneg_left h₁ hC'.le,
      mul_le_mul_of_nonneg_right h₀ hπ, mul_le_mul_of_nonneg_left hδ (mul_pos hk' ht).le,mul_le_mul_of_nonneg_right h₀ hC'.le]
  have hv : |M.im| ≤ 4*ρ^2*C*t := by
    rw [hi,abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (d.bounded hb.1) (sq_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ρ^2*C by positivity)]
  exact M.norm_le_abs_re_add_abs_im.trans ((add_le_add he hv).trans_eq (by unfold impedanceCap; ring))

def errorCap (ρ π₀ C : ℝ) := 6*C + 3*C*impedanceCap ρ π₀ C

private theorem window_point (ht : 0 < t) (ht' : t ≤ 1) (hτ : e.τ = 4*π*t)
    (hρ : 101/100 ≤ ρ) (hπ : 0 ≤ π₀) (hC : 1 ≤ C) (hk : k ∈ Ioc (1:ℝ) 2)
    (hx : x ∈ Ioc (1:ℝ) (101/100)) (hb : k ∈ band b t) (hδ : δ ≤ C)
    (hM : impedanceCap ρ π₀ C*t ≤ 1)
    {P : Solution (thermal e t) k (Ioi t)} (ho : Outgoing P) (hN : N = P.N (t*ρ))
    (d : Disk t ρ π₀ k N b C δ (P.M (t*ρ))) :
    window e t ρ x (101/100) k ≤ 4*ρ^2*(exteriorSpectrum e k - 1 + errorCap ρ π₀ C*t) := by
  subst N
  have hk' := zero_lt_one.trans hk.1
  have hρ' : 1 < ρ := by linarith
  have ha := lt_mul_of_one_lt_right ht hρ'
  have hn := ho.N_pos ht.le hk' ha
  have hm := d.small_bound ht ht' hρ' hπ hC hk hb hδ (ho.M_im ht.le ha) hn
  have hph := exteriorSpectrum_physical e
  rw [show horizonScale e = t by unfold horizonScale; rw [hτ]; field_simp] at hph
  obtain ⟨Q,hi⟩ := exists_incoming (thermal_speed e ht) ht k
  let p := project ho hi ht hk' hρ'
  have hc := hi.contracts ht ha
  have hd : 0 < Complex.normSq (Q.field (t*ρ)+P.M (t*ρ)*Q.velocity (t*ρ)) := p.d_pos hρ'
  have hg := lower hd ⟨Complex.normSq_nonneg _,hc.rows.1⟩ (estimate_denom hc (hm.trans hM))
    hn (d.bounded hb.1) (norm_nonneg _)
  rw [window_eq e t ρ k hx.2,hph.eq_wave (thermal_speed e ht) ht hk' ho hi ha,ho.wall_eq ht hk' ha]
  apply (hi.flight_loss ht hx.1 hx.2 hρ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc' := zero_lt_one.trans_le hC
  have hu : k+1/k^2 ≤ 3 := by
    linarith [div_le_one_of_le₀ (one_le_pow₀ hk.1.le (n := 2)) (sq_nonneg _),hk.2]
  unfold errorCap
  linarith only [hg,d.density hb,mul_le_mul_of_nonneg_left hu (mul_pos hc' ht).le,
    mul_le_mul_of_nonneg_left hm hc'.le]

end Single

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r N : ℕ → ℝ → ℝ} {ρ π₀ B : ℝ}

theorem Control.windows {p : Prop} {g : ℕ → Exterior} (d : Control e t N ρ π₀ p) (hl : CoreLimit g t)
    (hτ : ∀ᶠ n in atTop, (e n).τ = 4*π*t n)
    (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hs : Spectrum.SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ x ∈ Ioc (1:ℝ) (101/100),
      (∫ k in (1:ℝ)..2, window (e n) (t n) ρ x (101/100) k) ≤ K * t n := by
  let J := Ioc (1:ℝ) 2
  let E := errorCap ρ π₀ d.C
  let M := ∫ k in J, Spectrum.correction muStar AStar k * Spectrum.p k
  let V := ∫ k in J, Spectrum.p k
  have sub : J ⊆ Ioi 0 := fun _ h => zero_lt_one.trans h.1
  have hx := hs.bands (fun _ => J) (fun _ => sub)
  have hc := (hl.cold.sqrt.const_mul d.b)
  rw [Real.sqrt_zero,mul_zero] at hc
  have hu := hl.cold.const_mul (impedanceCap ρ π₀ d.C)
  rw [mul_zero] at hu
  let K := exp 2 * (4*ρ^2)*(4*π*(1+M) + E*V)
  refine ⟨|K|,abs_nonneg _,?_⟩
  filter_upwards [d.disk,hl.cold.eventually_lt_const zero_lt_one,hl.log_one,
    hc.eventually_lt_const zero_lt_one,hu.eventually_lt_const zero_lt_one,
    d.bound,hτ,hx.eventually_lt_const zero_lt_one]
    with n hn ht hl' hb hm hδ hτ' hq
  have ht' := scale_pos hl.scale n
  have hf : 101/100 ≤ ρ := by linarith
  let I := ∫ k in J, exteriorSpectrum (e n) k*Spectrum.p k
  have he : I - V ≤ (1+M)*(4*π*t n) := by
    change (I-V)/(e n).τ-M < 1 at hq
    rw [hτ'] at hq
    exact (div_le_iff₀ (by positivity)).mp (by linarith only [hq])
  intro x hr
  have hw := (window_cont (e n) (t n) (101/100) hr.1 (by linarith : 1 < ρ))
  have hi : IntegrableOn (window (e n) (t n) ρ x (101/100)) J :=
    hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ha : IntegrableOn (fun k => exteriorSpectrum (e n) k * Spectrum.p k) J :=
    (hs.integrable n).mono_set sub
  have hP := Spectrum.integrable_p.mono_set sub
  have hh : IntegrableOn (fun k => exteriorSpectrum (e n) k*Spectrum.p k - Spectrum.p k) J := ha.sub hP
  have hh' := hP.const_mul (E*t n)
  have hh'' := (hh.add hh').const_mul (exp 2*(4*ρ^2))
  simp only [Pi.add_apply] at hh''
  rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
  apply (setIntegral_mono_on hi hh'' measurableSet_Ioc ?_).trans
  · rw [integral_const_mul,integral_add hh hh',integral_sub ha hP,integral_const_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self K) ht'.le)
    unfold K
    change exp 2*(4*ρ^2)*(I-V+ E*t n*V) ≤ _
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ exp 2*(4*ρ^2) by positivity)]
  intro k hk
  have hk' := zero_lt_one.trans hk.1
  obtain ⟨P,ho,hN,hD,_⟩ := hn k hk'
  have hk'' : k ∈ band d.b (t n) := ⟨hb.le.trans hk.1.le,by linarith [hk.2]⟩
  have hl₀ := window_point ht' ht.le hτ' hf hπ d.Cpos hk hr hk'' hδ hm.le ho hN hD
  have hl₁ := (window_bounds (e n) (t n) k hr.1 hr.2 (by linarith : 1 < ρ)).1
  have hu' : 1 ≤ exp 2*Spectrum.p k := by
    unfold Spectrum.p
    rw [← mul_div_assoc,le_div_iff₀ (Spectrum.exp_sub_one_pos hk')]
    linarith only [Real.exp_le_exp.mpr hk.2,
      mul_le_mul_of_nonneg_left (one_le_pow₀ hk.1.le (n := 3)) (exp_pos 2).le]
  refine (le_mul_of_one_le_left hl₁ hu').trans ((mul_le_mul_of_nonneg_left hl₀
    (zero_le_one.trans hu')).trans_eq ?_)
  unfold E
  ring

theorem Control.cost {p : Prop} {g : ℕ → Exterior} (d : Control e t N ρ π₀ p) (hl : CoreLimit g t)
    (hτ : ∀ᶠ n in atTop, (e n).τ = 4*π*t n)
    (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hs : Spectrum.SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar)
    (hc : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (hu : ∀ᶠ n in atTop, u n ≤ B*t n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      budget (u n) (speed (e n) (t n) (r n)) ≤ K*t n := by
  obtain ⟨K,hK,hw⟩ := d.windows hl hτ hρ hπ hs
  refine ⟨1 + 2*B^2 + 72*K,by nlinarith,?_⟩
  filter_upwards [hw,hc,hu,hl.cold.eventually_lt_const zero_lt_one] with n hn hc' hu' ht
  apply (budget_bound hc' (by linarith : 101/100 ≤ ρ) _ hn).trans
  linarith only [pow_le_pow_left₀ hc'.start.1.le hu' 2,hc'.pos,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc'.pos.le ht.le) (sq_nonneg B)]

end HawkingRadiation.Inner
