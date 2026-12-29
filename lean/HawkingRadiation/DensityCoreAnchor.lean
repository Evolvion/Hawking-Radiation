import HawkingRadiation.DensityCoreClosure
import Mathlib.Analysis.Complex.ExponentialBounds
import HawkingRadiation.DensityCoreFlight

/-! # The finite harmonic coordinate

All estimates on the fixed radial interval use the speed g. In
particular, no convergence rate for a derivative of a field is needed.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

/-- The constant π₀ is common to the two harmonic coordinates. -/
def harmonic (ρ π₀ : ℝ) (e : Exterior) (x : ℝ) := π₀ + ∫ z in x..ρ, 1/(z^2*e.g z)
def startTime (ρ π₀ t : ℝ) (e : Exterior) := t * harmonic ρ π₀ e (101/100)
def path (ρ π₀ t : ℝ) (e : Exterior) := mixedRadius e t (startTime ρ π₀ t e)
def inner (ρ π₀ t : ℝ) (e : Exterior) := full ρ t (harmonic ρ π₀ e) e
  (startTime ρ π₀ t e) (path ρ π₀ t e)

variable {e f : Exterior} {ρ π₀ a x y d : ℝ}

private theorem one_lt {x : ℝ} (hx : x ∈ Icc (101/100) ρ) : 1 < x := by linarith [hx.1]

theorem inv_cont (e : Exterior) :
    ContinuousOn (fun z => 1/(z^2*e.g z)) (Ioi 1) := by
  have hg : ContinuousOn e.g (Ici 1) := e.cA.mul e.cf
  exact continuousOn_const.div ((continuousOn_id.pow 2).mul (hg.mono Ioi_subset_Ici_self))
    (fun z hz => by
      have hh := (e.speed_bounds hz).1
      have hp := zero_lt_one.trans (show 1 < z from hz)
      change z^2 * e.g z ≠ 0
      positivity)

theorem dharmonic (e : Exterior) (π₀ : ℝ) (hρ : 1 < ρ) (hx : 1 < x) :
    HasDerivAt (harmonic ρ π₀ e) (-(1/(x^2*e.g x))) x := by
  have hc := inv_cont e
  exact (intervalIntegral.integral_hasDerivAt_left
    (hc.mono (ordConnected_Ioi.uIcc_subset hx hρ)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (isOpen_Ioi.continuousOn_iff.mp hc hx)).const_add π₀

theorem harmonic_cont (e : Exterior) (π₀ : ℝ) (hρ : 60 ≤ ρ) :
    ContinuousOn (harmonic ρ π₀ e) (Icc (101/100) ρ) :=
  fun _ hx => (dharmonic e π₀ (by linarith) (one_lt hx)).continuousAt.continuousWithinAt

theorem harmonic_start (e : Exterior) (hρ : 60 ≤ ρ) (hπ₀ : 0 ≤ π₀) :
    1 ≤ harmonic ρ π₀ e (101/100) := by
  let d := (101/100:ℝ)
  let m := (121/100:ℝ)
  have hd : 1 < d := by unfold d; norm_num
  have hm : d < m := by unfold d m; norm_num
  have hr : m ≤ ρ := by unfold m; linarith
  let G (z : ℝ) := 1/(z^2*e.g z)
  have hi {x y : ℝ} (hx : 1 < x) (hy : 1 < y) : IntervalIntegrable G volume x y :=
    ((inv_cont e).mono (ordConnected_Ioi.uIcc_subset hx hy)).intervalIntegrable
  have hh : (∫ z in d..m, 1/(m*(z-1))) ≤ ∫ z in d..m, G z := by
    refine intervalIntegral.integral_mono_on hm.le ?_ (hi hd (hd.trans hm)) ?_
    · have h : ContinuousOn (fun z => 1/(m*(z-1))) (Icc d m) := by
        intro z hz
        have h₀ := sub_pos.mpr (hd.trans_le hz.1)
        have h₁ := zero_lt_one.trans (hd.trans hm)
        fun_prop (disch := positivity)
      exact h.intervalIntegrable_of_Icc hm.le
    intro z hz
    have hz' := hd.trans_le hz.1
    have hw := e.speed_bounds hz'
    have hp := zero_lt_one.trans hz'
    have hg := hw.1
    apply one_div_le_one_div_of_le (by positivity)
    have hg' := hw.2.1.trans hw.2.2
    have hu := mul_le_mul_of_nonneg_left hg' (sq_nonneg z)
    rw [show z^2*(1-1/z) = z*(z-1) by field_simp] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hz.2 (sub_nonneg.mpr hz'.le))
  have he : (∫ z in d..m, 1/(m*(z-1))) = (log (m-1)-log (d-1))/m := by
    have h' (z : ℝ) (hz : z ∈ uIcc d m) : 0 < z-1 := by
      rw [uIcc_of_le hm.le] at hz
      exact sub_pos.mpr (hd.trans_le hz.1)
    have hm' := zero_lt_one.trans (hd.trans hm)
    rw [sub_div]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z => log (z-1)/m) ?_ ?_
    · intro z hz
      apply ((((hasDerivAt_id' z).sub_const 1).log (h' z hz).ne').div_const m).congr_deriv
      rw [div_div,mul_comm]
    have hc : ContinuousOn (fun z => 1/(m*(z-1))) (uIcc d m) := by
      intro z hz
      have := h' z hz
      fun_prop (disch := positivity)
    exact hc.intervalIntegrable
  have hz : m ≤ log (m-1) - log (d-1) := by
    rw [← log_div (sub_pos.mpr (hd.trans hm)).ne' (sub_pos.mpr hd).ne',← exp_le_exp,
      exp_log (div_pos (sub_pos.mpr (hd.trans hm)) (sub_pos.mpr hd))]
    have h1 : exp m ≤ exp (1+1) := by rw [exp_le_exp]; unfold m; norm_num
    rw [exp_add] at h1
    exact h1.trans (by unfold m d; nlinarith [exp_one_lt_three,exp_pos 1])
  have hg : 0 ≤ ∫ z in m..ρ, G z := by
    apply intervalIntegral.integral_nonneg hr
    intro z hz
    have := (e.speed_bounds ((hd.trans hm).trans_le hz.1)).1
    unfold G; positivity
  change 1 ≤ π₀ + ∫ z in d..ρ, G z
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi hd (hd.trans hm))
    (hi (hd.trans hm) ((hd.trans hm).trans_le hr))]
  exact le_add_of_nonneg_of_le hπ₀ (((one_le_div (zero_lt_one.trans (hd.trans hm))).mpr hz).trans
    (he.symm.trans_le (hh.trans (le_add_of_nonneg_right hg))))

def Floor (ρ a : ℝ) (e : Exterior) := ∀ x ∈ Icc (101/100) ρ, a ≤ e.g x

private theorem floor_inv (ha : 0 < a) (he : Floor ρ a e) (hx : x ∈ Icc (101/100) ρ) :
    ‖1/(x^2*e.g x)‖ ≤ 1/a := by
  have hh := he x hx
  have hp := ha.trans_le hh
  rw [norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le ha (hh.trans
    (le_mul_of_one_le_left hp.le (one_le_pow₀ (one_lt hx).le)))

theorem harmonic_lip (π₀ : ℝ) (ha : 0 < a) (he : Floor ρ a e)
    (hx : x ∈ Icc (101/100) ρ) (hy : y ∈ Icc (101/100) ρ) :
    |harmonic ρ π₀ e x - harmonic ρ π₀ e y| ≤ (1/a)*|y-x| := by
  have hh : uIcc x y ⊆ Icc (101/100) ρ := ordConnected_Icc.uIcc_subset hx hy
  have hi {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :=
    ((inv_cont e).mono (ordConnected_Ioi.uIcc_subset hb hc)).intervalIntegrable (μ := volume)
  unfold harmonic
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_add_adjacent_intervals
    (hi (one_lt hx) (one_lt hy)) (hi (one_lt hy) ((one_lt hy).trans_le hy.2)),
    add_sub_cancel_right,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => floor_inv ha he (hh (uIoc_subset_uIcc hz)))

theorem harmonic_bound (π₀ : ℝ) (ha : 0 < a) (he : Floor ρ a e)
    (hx : x ∈ Icc (101/100) ρ) : |harmonic ρ π₀ e x| ≤ |π₀|+ρ/a := by
  have h := harmonic_lip π₀ ha he hx (right_mem_Icc.mpr (hx.1.trans hx.2))
  rw [show harmonic ρ π₀ e ρ = π₀ by simp [harmonic],
    abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
  have h₀ := zero_lt_one.trans (one_lt hx)
  have he' : (1/a)*(ρ-x) ≤ ρ/a := by field_simp; linarith
  have hh := abs_sub_le (harmonic ρ π₀ e x) π₀ 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (by rw [add_comm]; exact add_le_add le_rfl (h.trans he'))

theorem harmonic_diff (π₀ : ℝ) (ha : 0 < a) (he : Floor ρ a e) (hf : Floor ρ a f)
    (hd : ∀ z ∈ Icc (101/100) ρ, |e.g z-f.g z| ≤ d) (hx : x ∈ Icc (101/100) ρ) :
    |harmonic ρ π₀ e x - harmonic ρ π₀ f x| ≤ (ρ/a^2)*d := by
  have h₀ := one_lt hx
  have hr := h₀.trans_le hx.2
  have hh (g : Exterior) :=
    ((inv_cont g).mono (ordConnected_Ioi.uIcc_subset h₀ hr)).intervalIntegrable (μ := volume)
  unfold harmonic
  rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub (hh e) (hh f),← Real.norm_eq_abs]
  have h : ‖∫ z in x..ρ, 1/(z^2*e.g z) - 1/(z^2*f.g z)‖ ≤ (d/a^2)*|ρ-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z hz
    rw [uIoc_of_le hx.2] at hz
    have hu : z ∈ Icc (101/100) ρ := ⟨hx.1.trans hz.1.le,hz.2⟩
    have hv := one_lt hu
    have hp := zero_lt_one.trans hv
    have hg := ha.trans_le (he z hu)
    have hg' := ha.trans_le (hf z hu)
    have hw : a^2 ≤ z^2*e.g z*f.g z := by
      rw [sq a,mul_assoc]
      exact (mul_le_mul (he z hu) (hf z hu) ha.le hg.le).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv.le))
    rw [show 1/(z^2*e.g z) - 1/(z^2*f.g z) = (f.g z-e.g z)/(z^2*e.g z*f.g z) by
      field_simp,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < z^2*e.g z*f.g z),
      abs_sub_comm]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hw).trans
      (div_le_div_of_nonneg_right (hd z hu) (sq_nonneg _))
  have hd' := (abs_nonneg _).trans (hd _ hx)
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
  apply h.trans
  field_simp
  nlinarith only [mul_nonneg hd' (zero_lt_one.trans h₀).le]

end HawkingRadiation.Density
