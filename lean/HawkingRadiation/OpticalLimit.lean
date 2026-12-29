import HawkingRadiation.Optical
import HawkingRadiation.ThroatIntegral
import HawkingRadiation.LowerLimit

/-! # The optical lower limit

The matched radius d may move arbitrarily with n. The limiting argument
uses the actual inward orbit and the starting speed g(d), not the value
of the lapse on the event horizon.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Throat

open Optical

/-- Conditions at an optical matching radius. The path is defined on
every finite optical interval, with the same initial radius. -/
structure Match (e : ℕ → Exterior) (t d : ℕ → ℝ) (R : ℕ → ℝ → ℝ) (A : ℝ) : Prop where
  scale : ∀ n, (e n).τ = 4*π*t n
  orbit : ∀ n s, 0 ≤ s → (e n).Inward (t n) (d n) s (R n)
  radius : Tendsto d atTop (𝓝 1)
  lapse : Tendsto (fun n => (e n).A (d n)) atTop (𝓝 A)
  speed : Tendsto (fun n => (e n).g (d n) / t n) atTop atTop

variable {e : ℕ → Exterior} {t d : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {A : ℝ}

theorem Match.d_gt (h : Match e t d R A) (n : ℕ) : 1 < d n := by
  have hc := h.orbit n 0 le_rfl
  have hm := hc.region 0 (left_mem_Icc.mpr le_rfl)
  exact hm.1.trans_le hm.2

theorem starting_ratio {a x : ℕ → ℝ} {β : ℝ} (hb : 0 < β)
    (ht : Tendsto (fun n => a n * x n) atTop atTop) :
    Tendsto (fun n => ratio β (a n) (x n)) atTop (𝓝 1) := by
  have hroot : Tendsto (fun n => root β (a n) (x n)) atTop atTop := by
    apply tendsto_sqrt_atTop.comp
    exact tendsto_atTop_mono (fun n => by nlinarith [sq_nonneg β])
      (ht.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  have he := ((hroot.atTop_add (tendsto_const_nhds (x := β))).const_div_atTop (2*β)).const_sub 1
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards with n
  have hp : 0 < root β (a n) (x n) + β := add_pos_of_nonneg_of_pos (sqrt_nonneg _) hb
  unfold ratio
  field_simp
  ring

theorem Match.ratio_limit (h : Match e t d R A) :
    Tendsto (fun n => ratio (4*π) (d n ^ 6 * (e n).A (d n))
      ((e n).g (d n) / t n ^ 2)) atTop (𝓝 1) := by
  apply starting_ratio (by positivity)
  have he := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h.speed
  apply tendsto_atTop_mono _ he
  intro n
  have hd := h.d_gt n
  have ha := (e n).A_pos hd.le
  have hg := ((e n).speed_bounds hd).1
  have hf := (e n).f_lt_one hd.le
  have hx : (e n).g (d n) ≤ d n ^ 6 * (e n).A (d n) :=
    (mul_le_of_le_one_right ha.le hf.le).trans
      (le_mul_of_one_le_left ha.le (one_le_pow₀ hd.le))
  change ((e n).g (d n) / t n)^2 ≤ _
  rw [div_pow, ← mul_div_assoc, sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hg.le) (sq_nonneg _)

theorem profile_eq {s : ℝ} (hs : 0 < s) :
    profile (4*π) A (exp (-(4*π*s))) = W s / A := by
  have hp := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  unfold W profile
  rw [exp_neg, show 1 - (exp (4*π*s))⁻¹ = (exp (4*π*s)-1)/exp (4*π*s) by field_simp]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv, mul_pow]
  have h := exp_pos (4*π*s)
  field_simp

/-- Any positive upper bound B for the limiting lapse is allowed.
This includes the case where the lapse tends to zero. -/
theorem Match.density_floor (h : Match e t d R A) {B : ℝ} (hB : 0 < B) (hAB : A ≤ B)
    {s : ℝ} (hs : 0 < s) :
    Lower (fun n => (e n).g (R n s) / t n ^ 2) (W s / B) := by
  let a := fun n => d n ^ 6 * (e n).A (d n)
  let z := fun n => ratio (4*π) (a n) ((e n).g (d n) / t n ^ 2) * exp (-(4*π*d n^2*s))
  have ha : Tendsto a atTop (𝓝 A) := by simpa [a] using (h.radius.pow 6).mul h.lapse
  have hz : Tendsto z atTop (𝓝 (exp (-(4*π*s)))) := by
    simpa [z, a] using h.ratio_limit.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (((h.radius.pow 2).const_mul (4*π)).mul_const s).neg)
  have hd : 0 < 1 - exp (-(4*π*s)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (by positivity)))
  have hm := ha.max (tendsto_const_nhds (x := B))
  rw [max_eq_right hAB] at hm
  have ht : Tendsto (fun n => profile (4*π) (max (a n) B) (z n)) atTop (𝓝 (W s / B)) := by
    rw [← profile_eq hs]
    exact ((tendsto_const_nhds (x := (4*π)^2)).div hm hB.ne').mul
      (hz.div ((hz.const_sub 1).pow 2) (pow_ne_zero _ hd.ne'))
  apply (Lower.of_tendsto ht).mono
  filter_upwards [hz.eventually_const_lt (exp_pos _)] with n hn
  have hdn := zero_lt_one.trans (h.d_gt n)
  have han : 0 < a n := mul_pos (by positivity) ((e n).A_pos (h.d_gt n).le)
  refine le_trans (b := profile (4*π) (a n) (z n)) ?_
    ((h.orbit n s hs.le).optical_lower hs.le (by positivity) (h.scale n))
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (sq_nonneg _) han (le_max_left _ _))
    (div_nonneg hn.le (sq_nonneg _))

theorem Match.density_limit (h : Match e t d R A) (hA : 0 < A) {s : ℝ} (hs : 0 < s) :
    Lower (fun n => (e n).g (R n s) / t n ^ 2) (W s / A) :=
  h.density_floor hA le_rfl hs

end HawkingRadiation.Throat
