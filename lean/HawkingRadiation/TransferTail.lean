import HawkingRadiation.TransferEnd
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Measurability

/-!
# The outgoing potential and energy estimates

For thermal radius R the absolute integral of the reduced potential
in the optical coordinate is ∫ |g'(R)|/R dR. A comparison primitive deals
with speeds that need not increase. The assumptions on the speed follow
from the field equations at any positive rescaling of the radius.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a b t r : ℝ}

structure Speed (g : ℝ → ℝ) (t : ℝ) : Prop where
  start : 0 ≤ t
  pos : ∀ {r}, t < r → 0 < g r
  le : ∀ {r}, t < r → g r ≤ 1
  diff : ∀ {r}, t < r → DifferentiableAt ℝ g r
  upper : ∀ {r}, t < r → deriv g r ≤ 1 / r

def thermal (e : Exterior) (t r : ℝ) : ℝ := e.g (r / t)

theorem thermal_speed (e : Exterior) (ht : 0 < t) : Speed (thermal e t) t := by
  have hd {x : ℝ} (hx : t < x) :
      HasDerivAt (thermal e t)
        (e.A (x / t) * (1 - e.f (x / t) - e.E (x / t) + e.P (x / t)) / x) x := by
    have hu := (one_lt_div ht).mpr hx
    have h := (e.dg hu).comp x ((hasDerivAt_id' x).div_const t)
    refine h.congr_deriv ?_
    have hx₀ := ht.trans hx
    field_simp
  refine ⟨ht.le, fun {_} hr => (e.speed_bounds ((one_lt_div ht).mpr hr)).1, ?_,
    fun {_} hr => (hd hr).differentiableAt, ?_⟩
  · intro x hx
    have hu := (one_lt_div ht).mpr hx
    exact (e.speed_bounds hu).2.1.trans (e.f_lt_one hu.le).le
  · intro x hx
    have hu := (one_lt_div ht).mpr hx
    rw [(hd hx).deriv]
    apply div_le_div_of_nonneg_right _ (ht.trans hx).le
    apply le_trans _ (e.lapse_le_one hu.le)
    exact mul_le_of_le_one_right (e.A_pos hu.le).le
      (by linarith [(abs_le.mp (e.radial hu.le)).2, e.f_pos hu])

/-- Absolute potential density in radial coordinates. -/
def density (g : ℝ → ℝ) (r : ℝ) : ℝ := |deriv g r| / r

def tail (g : ℝ → ℝ) (b : ℝ) : ℝ := ∫ r in Ioi b, density g r

namespace Speed

variable (h : Speed g t)

theorem radius_pos (h : Speed g t) (hr : t < r) : 0 < r := h.start.trans_lt hr

private def majorant (g : ℝ → ℝ) (r : ℝ) : ℝ := -(2 + g r) / r

private def rate (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 + g r) / r ^ 2 - deriv g r / r

private theorem drate (h : Speed g t) (hr : t < r) : HasDerivAt (majorant g) (rate g r) r := by
  have hr₀ := h.radius_pos hr
  refine ((((h.diff hr).hasDerivAt.const_add 2).neg).fun_div
    (hasDerivAt_id' r) hr₀.ne').congr_deriv ?_
  unfold rate
  simp only [Pi.neg_apply]
  field_simp
  ring

private theorem density_le (h : Speed g t) (hr : t < r) : density g r ≤ rate g r := by
  have hr₀ := h.radius_pos hr
  have hs := (le_div_iff₀ hr₀).mp (h.upper hr)
  unfold density rate
  field_simp
  rcases le_total 0 (deriv g r) with h' | h'
  · rw [abs_of_nonneg h']
    linarith [h.pos hr]
  · rw [abs_of_nonpos h']
    linarith [h.pos hr]

private theorem rate_pos (h : Speed g t) (hr : t < r) : 0 ≤ rate g r :=
  le_trans (div_nonneg (abs_nonneg _) (h.radius_pos hr).le) (h.density_le hr)

private theorem majorant_zero (h : Speed g t) : Tendsto (majorant g) atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl := hi.const_mul (-3)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop t] with r hr
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [h.le hr]) (h.radius_pos hr).le
  · filter_upwards [eventually_gt_atTop t] with r hr
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.pos hr]) (h.radius_pos hr).le

theorem density_integrable (h : Speed g t) (hb : t < b) : IntegrableOn (density g) (Ioi b) := by
  have hi := integrableOn_Ioi_deriv_of_nonneg (h.drate hb).continuousAt.continuousWithinAt
    (g' := rate g) (fun _ hx => h.drate (hb.trans hx)) (fun _ hx => h.rate_pos (hb.trans hx))
    h.majorant_zero
  apply Integrable.mono' hi
  · exact (show Measurable (density g) from
      by simpa only [Real.norm_eq_abs] using! (measurable_deriv g).norm.div measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr₀ := h.radius_pos (hb.trans hr)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ density g r from
      div_nonneg (abs_nonneg _) hr₀.le)]
    exact h.density_le (hb.trans hr)

/-- A finite improper integral, without any bound on the ADM mass. -/
theorem tail_bound (h : Speed g t) (hb : t < b) : tail g b ≤ 3 / b := by
  have hd : ∀ x ∈ Ioi b, HasDerivAt (majorant g) (rate g x) x :=
    fun _ hx => h.drate (hb.trans hx)
  have hc := (h.drate hb).continuousAt.continuousWithinAt (s := Ici b)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd
    (fun _ hx => h.rate_pos (hb.trans hx)) h.majorant_zero
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi h.majorant_zero
  refine (setIntegral_mono_on (h.density_integrable hb) hi measurableSet_Ioi
    (fun _ hx => h.density_le (hb.trans hx))).trans ?_
  rw [he, majorant, zero_sub, neg_div, neg_neg]
  exact div_le_div_of_nonneg_right (by linarith [h.le hb]) (h.radius_pos hb).le

end Speed

namespace Wave

variable (w : Wave g k (Ioi t))

/-- The state for the reduced one-dimensional scattering equation. -/
def Y (r : ℝ) : ℝ := r * w.u r
def Z (r : ℝ) : ℝ := g r * w.u r / k + r * w.v r
def freeEnergy (r : ℝ) : ℝ := w.Y r ^ 2 + w.Z r ^ 2

theorem dY (h : Speed g t) (hk : 0 < k) (hr : t < r) :
    HasDerivAt w.Y (k * w.Z r / g r) r := by
  refine ((hasDerivAt_id' r).fun_mul (w.du hr)).congr_deriv ?_
  have hg := h.pos hr
  unfold Z
  field_simp

theorem dZ (h : Speed g t) (hk : 0 < k) (hr : t < r) :
    HasDerivAt w.Z (deriv g r * w.Y r / (k * r) - k * w.Y r / g r) r := by
  have hr₀ := h.radius_pos hr
  refine ((((h.diff hr).hasDerivAt.fun_mul (w.du hr)).div_const k).fun_add
    ((hasDerivAt_id' r).fun_mul (w.dv hr hr₀))).congr_deriv ?_
  have hg := h.pos hr
  unfold Y
  field_simp
  ring

theorem dfreeEnergy (h : Speed g t) (hk : 0 < k) (hr : t < r) :
    HasDerivAt w.freeEnergy (2 * w.Y r * w.Z r * deriv g r / (k * r)) r := by
  refine (((w.dY h hk hr).fun_pow 2).fun_add ((w.dZ h hk hr).fun_pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem positive_of_limit {L : ℝ} (h : Speed g t) (hL : 0 < L)
    (htop : Tendsto w.freeEnergy atTop (𝓝 L)) (hr : t < r) : 0 < w.freeEnergy r := by
  by_contra! hle
  have hY : w.Y r = 0 := by unfold freeEnergy at hle; nlinarith [sq_nonneg (w.Z r)]
  have hZ : w.Z r = 0 := by unfold freeEnergy at hle; nlinarith [sq_nonneg (w.Y r)]
  have hu := (mul_eq_zero.mp hY).resolve_left (h.radius_pos hr).ne'
  unfold Z at hZ
  rw [hu, mul_zero, zero_div, zero_add] at hZ
  have hv := (mul_eq_zero.mp hZ).resolve_left (h.radius_pos hr).ne'
  obtain ⟨x, hx, hx'⟩ := ((eventually_gt_atTop r).and (htop.eventually_const_lt hL)).exists
  have he := w.contraction (convex_Ioi t) (Ioi_subset_Ioi h.start) hr (hr.trans hx) hx.le
  simp only [energy, hu, hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at he
  have hux : w.u x = 0 := by nlinarith [sq_nonneg (w.v x)]
  have hvx : w.v x = 0 := by nlinarith [sq_nonneg (w.u x)]
  simp [freeEnergy, Y, Z, hux, hvx] at hx'

/-- Integrating the signed logarithmic energy derivative gives the sharp
exponent with the actual absolute potential integral. -/
theorem free_log_bound {L : ℝ} (h : Speed g t) (hk : 0 < k) (hL : 0 < L)
    (htop : Tendsto w.freeEnergy atTop (𝓝 L)) (hb : t < b) :
    |log L - log (w.freeEnergy b)| ≤ tail g b / k := by
  let f (x : ℝ) := log (w.freeEnergy x)
  have hd {x : ℝ} (hx : t < x) := (w.dfreeEnergy h hk hx).log
    (w.positive_of_limit h hL htop hx).ne'
  have bound (x : ℝ) (hx : b < x) : |deriv f x| ≤ density g x / k := by
    have hx' := hb.trans hx
    have hp := w.positive_of_limit h hL htop hx'
    have hx₀ := h.radius_pos hx'
    have hi : |2 * w.Y x * w.Z x| ≤ w.freeEnergy x := by
      unfold freeEnergy
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (w.Y x + w.Z x), sq_nonneg (w.Y x - w.Z x)]
    unfold f
    rw [(hd hx').deriv, abs_div, abs_of_pos hp, abs_div, abs_of_pos (mul_pos hk hx₀),
      abs_mul, density]
    field_simp
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hi (abs_nonneg (deriv g x))
  have hi : IntegrableOn (deriv f) (Ioi b) := by
    apply Integrable.mono' ((Integrable.div_const (h.density_integrable hb) k))
      (measurable_deriv f).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact bound x hx
  have hf : ∀ x ∈ Ioi b, HasDerivAt f (deriv f x) x :=
    fun _ hx => (hd (hb.trans hx)).differentiableAt.hasDerivAt
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd hb).continuousAt.continuousWithinAt hf hi (htop.log hL.ne')
  change |log L - f b| ≤ _
  rw [← he, tail, ← integral_div]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs
    (Integrable.div_const (h.density_integrable hb) k) measurableSet_Ioi bound)

theorem free_upper {L : ℝ} (h : Speed g t) (hk : 0 < k) (hL : 0 < L)
    (htop : Tendsto w.freeEnergy atTop (𝓝 L)) (hb : t < b) :
    w.freeEnergy b ≤ exp (tail g b / k) * L := by
  have he := (abs_le.mp (w.free_log_bound h hk hL htop hb)).1
  rw [← Real.log_le_log_iff (w.positive_of_limit h hL htop hb)
    (mul_pos (exp_pos _) hL), Real.log_mul (exp_pos _).ne' hL.ne', Real.log_exp]
  linarith

end Wave

namespace Solution

variable (P : Solution g k (Ioi t))

def reducedField (r : ℝ) : ℂ := ⟨P.re.Y r, P.im.Y r⟩
def reducedVelocity (r : ℝ) : ℂ := ⟨P.re.Z r, P.im.Z r⟩

theorem reduced_area (r : ℝ) :
    wedge (P.reducedField r) (P.reducedVelocity r) =
      r ^ 2 * wedge (P.field r) (P.velocity r) := by
  simp only [reducedField, reducedVelocity, Wave.Y, Wave.Z, wedge, field, velocity]
  ring

theorem reduced_mix (x y r : ℝ) : (P.mix x y).freeEnergy r =
    dot (P.reducedField r) x y ^ 2 + dot (P.reducedVelocity r) x y ^ 2 := by
  simp only [mix, Wave.freeEnergy, Wave.Y, Wave.Z, Wave.combine, reducedField, reducedVelocity, dot]
  ring

theorem reduced_norm (r : ℝ) :
    Complex.normSq (P.reducedField r) = r ^ 2 * Complex.normSq (P.field r) := by
  simp only [Complex.normSq_apply, reducedField, Wave.Y, field]
  ring

end Solution

/-- Outgoing unit energy normalization at infinity in the reduced variables. -/
def Outgoing (P : Solution g k (Ioi t)) : Prop :=
  FreeEnd atTop P.reducedField P.reducedVelocity 1

namespace Outgoing

variable {P : Solution g k (Ioi t)}

theorem area (ho : Outgoing P) (ht : 0 ≤ t) (ha : t < a) :
    a ^ 2 * wedge (P.field a) (P.velocity a) = 1 := by
  have hc : Tendsto (fun _ : ℝ => a ^ 2 * wedge (P.field a) (P.velocity a)) atTop (𝓝 1) := by
    apply (FreeEnd.area ho).congr'
    filter_upwards [eventually_gt_atTop t] with r hr
    rw [P.reduced_area]
    exact P.det_eq (convex_Ioi t) (Ioi_subset_Ioi ht) ha hr
  exact tendsto_nhds_unique tendsto_const_nhds hc

theorem mix_tendsto (ho : Outgoing P) (x y : ℝ) :
    Tendsto (P.mix x y).freeEnergy atTop (𝓝 (x ^ 2 + y ^ 2)) := by
  apply (FreeEnd.direction ho (by norm_num) x y).congr'
  exact Eventually.of_forall fun r => (P.reduced_mix x y r).symm

theorem mix_upper (ho : Outgoing P) (h : Speed g t) (hk : 0 < k) (hb : t < b)
    (x y : ℝ) : (P.mix x y).freeEnergy b ≤ exp (tail g b / k) * (x ^ 2 + y ^ 2) := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with he | hp
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    simp [hx, hy, Solution.mix, Wave.freeEnergy, Wave.Y, Wave.Z, Wave.combine]
  · exact (P.mix x y).free_upper h hk hp (ho.mix_tendsto x y) hb

/-- The factor 2 from summing two component energy estimates is absent. -/
theorem field_bound (ho : Outgoing P) (h : Speed g t) (hk : 0 < k) (hb : t < b) :
    b ^ 2 * Complex.normSq (P.field b) ≤ exp (tail g b / k) := by
  have h₁ := dual_bound (z := P.reducedField b) (w := P.reducedVelocity b)
    (exp_pos (tail g b / k)).le
    (fun x y => (P.reduced_mix x y b).symm.trans_le (ho.mix_upper h hk hb x y)) 1 0
  rw [← P.reduced_norm]
  simpa only [one_mul, zero_mul, add_zero, one_pow, zero_pow, OfNat.ofNat_ne_zero,
    not_false_eq_true, mul_one, Complex.normSq_apply, sq] using h₁

/-- Inward transfer from 1/k eliminates the exponential blow-up at small k. -/
theorem small_frequency (ho : Outgoing P) (h : Speed g t) (hk : 0 < k) (hb : t < b)
    (hkb : k * b ≤ 1) :
    k ^ 2 * b ^ 4 * Complex.normSq (P.field b) ≤ 3 * exp 3 := by
  let c := 1 / k
  have hbc : b ≤ c := (le_div_iff₀ hk).mpr (by linarith)
  have hc := hb.trans_le hbc
  have ht : tail g c / k ≤ 3 := by
    refine (div_le_div_of_nonneg_right (h.tail_bound hc) hk.le).trans ?_
    unfold c
    field_simp
    exact le_rfl
  have hv (w : Wave g k (Ioi t)) :
      k ^ 2 * c ^ 4 * w.energy c ≤ 3 * w.freeEnergy c := by
    have hu : w.u c = k * w.Y c := by unfold Wave.Y c; field_simp
    have hw : w.v c = k * (w.Z c - g c * w.Y c) := by unfold Wave.Z Wave.Y c; field_simp; ring
    have hg : (g c * w.Y c) ^ 2 ≤ w.Y c ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [h.le hc, h.pos hc])
    have hv' : (w.Z c - g c * w.Y c) ^ 2 ≤ 2 * (w.Z c ^ 2 + (g c * w.Y c) ^ 2) := by
      nlinarith [sq_nonneg (w.Z c + g c * w.Y c)]
    unfold Wave.energy Wave.freeEnergy
    rw [hu, hw, show k ^ 2 * c ^ 4 = 1 / k ^ 2 by unfold c; field_simp]
    field_simp
    nlinarith [sq_nonneg (w.Z c)]
  have he (x y : ℝ) : k ^ 2 * b ^ 4 * (P.mix x y).energy b ≤
      3 * exp 3 * (x ^ 2 + y ^ 2) := by
    have hm := (P.mix x y).inward_contraction (convex_Ioi t) (Ioi_subset_Ioi h.start) hb hc hbc
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg k)).trans ?_
    rw [← mul_assoc]
    refine (hv _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ho.mix_upper h hk hc x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht) (by positivity))) (by norm_num)
  let d := Complex.normSq (P.field b)
  rcases (Complex.normSq_nonneg (P.field b)).eq_or_lt with hd | hd
  · rw [← hd, mul_zero]; positivity
  apply le_of_mul_le_mul_right _ hd
  have h₁ := he (P.field b).re (P.field b).im
  rw [P.mix_energy, show dot (P.field b) (P.field b).re (P.field b).im = d by
    simp [dot, d, Complex.normSq_apply],
    show (P.field b).re ^ 2 + (P.field b).im ^ 2 = d by simp [sq, d, Complex.normSq_apply]] at h₁
  rw [mul_assoc _ (Complex.normSq _)]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (mul_nonneg (sq_nonneg k) (by positivity))).trans (by simpa only [sq] using h₁)

end Outgoing

end HawkingRadiation.Transfer
