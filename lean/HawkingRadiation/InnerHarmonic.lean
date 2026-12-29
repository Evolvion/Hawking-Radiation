import HawkingRadiation.InnerLaunch

/-! # Exact first variation on the harmonic part of the path -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

variable {e : Exterior} {t u k ρ π₀ m q δ x z s : ℝ} {r : ℝ → ℝ}

def rotate (k θ z A V : ℝ) :=
  (A-cos (k*z))*sin (θ-k*z) + (V-sin (k*z))*cos (θ-k*z)

theorem rotate_V (k z A V : ℝ) :
    rotate k (k*z) z A V = V-sin (k*z) := by simp [rotate]

theorem rotate_A (k z A V : ℝ) :
    rotate k (π/2+k*z) z A V = A-cos (k*z) := by simp [rotate]

theorem rotate_bound (k θ z A V : ℝ) :
    |rotate k θ z A V| ≤ |A-cos (k*z)| + |V-sin (k*z)| := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))

theorem drotate {a b : ℝ → ℝ} {da db : ℝ} (θ : ℝ)
    (ha : HasDerivAt a da z) (hb : HasDerivAt b db z) :
    HasDerivAt (fun u => rotate k θ u (a u) (b u))
      ((da+k*b z)*sin (θ-k*z) + (db-k*a z)*cos (θ-k*z)) z := by
  have hd := (hasDerivAt_id' z).const_mul k
  have ht := hd.const_sub θ
  apply ((((ha.fun_sub hd.cos).fun_mul ht.sin)).fun_add
    ((hb.fun_sub hd.sin).fun_mul ht.cos)).congr_deriv
  ring

namespace Setup

variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem on_path (hz : u ≤ z) : r z ∈ Ioc 1 ρ :=
  Ioc_subset_Ioc_right h.wall_le (h.core.region _ hz)

theorem ca : ContinuousOn (fun z => w.A (r z)) (Ici u) :=
  fun z hz => (w.dA _ (h.on_path hz).1).continuousAt.comp_continuousWithinAt (h.core.cont z hz)

theorem cv : ContinuousOn (fun z => w.V (r z)) (Ici u) :=
  fun z hz => (w.dV _ (h.on_path hz).1).continuousAt.comp_continuousWithinAt (h.core.cont z hz)

theorem dV (hz : z ∈ Ioo u 1) :
    HasDerivAt (fun s => w.V (r s)) (k*w.A (r z)) z := by
  have hx := (h.on_path hz.1.le).1
  have ha := e.A_pos hx.le
  have hg := (e.speed_bounds hx).1
  have ht := h.core.pos
  have hp := zero_lt_one.trans hx
  apply ((w.dV _ hx).comp z (h.core.ode z hz.1 hz.2.ne)).congr_deriv
  rw [speed,jac,ite_eq_left hz.2.le,Exterior.Dcore,Exterior.potential]
  field_simp

theorem dA (hz : z ∈ Ioo u 1) :
    HasDerivAt (fun s => w.A (r s)) (-k*r z^4*w.V (r z)) z := by
  have hx := (h.on_path hz.1.le).1
  have ha := e.A_pos hx.le
  have hg := (e.speed_bounds hx).1
  have ht := h.core.pos
  apply ((w.dA _ hx).comp z (h.core.ode z hz.1 hz.2.ne)).congr_deriv
  rw [speed,jac,ite_eq_left hz.2.le,Exterior.Dcore,Exterior.potential]
  field_simp

theorem harmonic_identity (θ : ℝ) (hs : s ∈ Icc u 1) :
    rotate k θ s (w.A (r s)) (w.V (r s)) =
      rotate k θ u (w.A (r u)) (w.V (r u)) -
      ∫ z in u..s, k*(r z^4-1)*w.V (r z)*sin (θ-k*z) := by
  have hc : ContinuousOn (fun z => k*(r z^4-1)*w.V (r z)*sin (θ-k*z)) (Ici u) := by
    have hr := h.core.cont
    have hv := h.cv w
    fun_prop
  have hm : ContinuousOn (fun z => rotate k θ z (w.A (r z)) (w.V (r z))) (Ici u) := by
    have ha := h.ca w
    have hv := h.cv w
    unfold rotate
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hm.neg.mono Icc_subset_Ici_self) (fun z hz => by
      have hh : z ∈ Ioo u 1 := ⟨hz.1,hz.2.trans_le hs.2⟩
      apply ((drotate (k := k) θ (h.dA w hh) (h.dV w hh)).neg).congr_deriv
      ring)
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1 (μ := volume))
  simp only [Pi.neg_apply] at he
  linarith only [he]

theorem V_small (hs : s ∈ Icc u 1) :
    |w.V (r s)| ≤ 7*q^3*s := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have hu : ∀ a : ℝ, a = 1 ∨ a = -1 →
      a*w.V (r s)-2*k*s ≤ a*w.V (r u)-2*k*u := by
    intro a ha
    apply Density.anti (F := fun z => a*w.V (r z)-2*k*z) hs.1
      (((continuousOn_const.mul (h.cv w)).sub
        (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self)
    intro z hz _
    refine ⟨_, ((h.dV w ⟨hz.1,hz.2.trans_le hs.2⟩).const_mul a).fun_sub
      ((hasDerivAt_id' z).const_mul (2*k)),?_⟩
    have hh := abs_le.mp (w.bound (h.on_path hz.1.le) h.energy).1
    rcases ha with ha|ha <;> rw [ha] <;>
      linarith only [mul_le_mul_of_nonneg_left hh.1 hk.le,mul_le_mul_of_nonneg_left hh.2 hk.le]
  have hv := h.launchV w (left_mem_Icc.mpr h.wall_le)
  rw [h.core.top] at hu
  have hs₀ := h.core.start.1.trans_le hs.1
  have hz : k ≤ q^3 := h.freq.2.trans (le_self_pow₀ h.one (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [hu 1 (.inl rfl),hu (-1) (.inr rfl),
    (abs_le.mp hv).1,(abs_le.mp hv).2,mul_le_mul_of_nonneg_left (h.time.trans hs.1)
      (show 0 ≤ q^3 by positivity),mul_pos hk h.core.start.1,mul_le_mul_of_nonneg_right hz hs₀.le]

theorem source (hz : z ∈ Icc u 1) :
    |k*(r z^4-1)*w.V (r z)| ≤ 105*q^4*(z*(r z-1)) := by
  have hp := h.pos
  have hk := h.freq.1
  have hx := h.core.region z hz.1
  have hr := zero_lt_one.trans hx.1
  have hi := sub_nonneg.mpr hx.1.le
  have hu : r z^4 - 1 ≤ 15*(r z-1) := by
    have hh : r z^3 + r z^2 + r z + 1 ≤ 15 := by
      linarith only [hx.2,pow_le_pow_left₀ hr.le hx.2 2,pow_le_pow_left₀ hr.le hx.2 3]
    linarith only [mul_le_mul_of_nonneg_right hh hi]
  have hf := sub_nonneg.mpr (one_le_pow₀ hx.1.le (n := 4))
  rw [abs_mul,abs_of_nonneg (mul_nonneg hk.le hf)]
  exact (mul_le_mul (mul_le_mul h.freq.2 hu hf hp.le) (h.V_small w hz) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem launch_error (θ : ℝ) :
    |rotate k θ u (w.A (r u)) (w.V (r u))| ≤ 20*q^11*t^2 + q*t*δ := by
  apply (rotate_bound ..).trans
  rw [h.core.top,h.start]
  have hr := left_mem_Icc.mpr h.wall_le
  linarith only [h.launchA_cos w hr,h.launchV_sin w hr,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 8 ≤ 11)) (sq_nonneg t)]

theorem phase_error {θ C : ℝ} (hs : s ∈ Icc u 1) (hC : 0 ≤ C)
    (hb : ∀ z ∈ Icc u s, |sin (θ-k*z)| ≤ C) :
    |rotate k θ s (w.A (r s)) (w.V (r s))| ≤
      20*q^11*t^2 + q*t*δ + 105*q^5*t*C := by
  have hp := h.pos
  have hr := h.core.cont
  have hv := h.cv w
  have hf : ContinuousOn (fun z => k*(r z^4-1)*w.V (r z)*sin (θ-k*z)) (Ici u) := by fun_prop
  have hg : ContinuousOn (fun z => z*(r z-1)) (Ici u) := by fun_prop
  rw [h.harmonic_identity w θ hs]
  apply (abs_sub _ _).trans (add_le_add (h.launch_error w θ) ?_)
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
  have hi := (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1 (μ := volume)
  apply (intervalIntegral.integral_mono_on hs.1
    ((hf.norm.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
    (hi.const_mul (105*q^4*C)) ?_).trans
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ((mass_bound h.core hs).trans h.cost)
      (by positivity : 0 ≤ 105*q^4*C)).trans_eq (by ring)
  intro z hz
  rw [Real.norm_eq_abs,abs_mul]
  have hu := h.source w ⟨hz.1,hz.2.trans hs.2⟩
  exact (mul_le_mul hu (hb z hz) (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq (by ring)

theorem early_V (hs : s ∈ Icc u 1) :
    |w.V (r s)-sin (k*s)| ≤ 20*q^11*t^2 + q*t*δ + 105*q^6*t*s := by
  have hp := h.pos
  have hs₀ := h.core.start.1.trans_le hs.1
  have hk := h.freq.1
  have hh := h.phase_error w (θ := k*s) hs (mul_pos hp hs₀).le (by
    intro z hz
    refine abs_sin_le_abs.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz.2 hk.le))]
    exact (sub_le_self _ (mul_pos hk (h.core.start.1.trans_le hz.1)).le).trans
      (mul_le_mul_of_nonneg_right h.freq.2 hs₀.le))
  rw [rotate_V] at hh
  exact hh.trans_eq (by ring)

theorem early_A (hs : s ∈ Icc u 1) :
    |w.A (r s)-cos (k*s)| ≤ 20*q^11*t^2 + q*t*δ + 105*q^5*t := by
  have hh := h.phase_error w (θ := π/2+k*s) hs zero_le_one (fun _ _ => abs_sin_le_one _)
  rw [rotate_A,mul_one] at hh
  exact hh

end Setup

end HawkingRadiation.Inner
