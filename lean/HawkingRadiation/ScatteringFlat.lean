import HawkingRadiation.Scattering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quantitative flat limit of a reflecting solution

We compare with free rotation using (r u, u/k + r v). The second
coordinate has no derivative of g, so a uniform bound on the mass
seen up to the test radius suffices.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {a b k r t m : ℝ}

private theorem increment_bound {f f' : ℝ → ℝ} {C : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc a b, |f' x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  rcases hab.eq_or_lt with he | h
  · simp [he]
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  have hl := hb x (Ioo_subset_Icc_self hx)
  rwa [he, abs_div, abs_of_pos (sub_pos.mpr h), div_le_iff₀ (sub_pos.mpr h)] at hl

namespace Reflecting

variable {w : Wave g k (Ioi t)}

theorem component_bounds (hw : Reflecting w a) (hg : Speed g t) (ha : t < a)
    (hr : a ≤ r) : |w.u r| ≤ 1 ∧ |w.v r| ≤ 1 := by
  have he := hw.field_le_one hg ha hr
  rw [abs_le, abs_le]
  constructor <;> constructor <;> nlinarith [sq_nonneg (w.v r), sq_nonneg (w.u r)]

theorem velocity_bound (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hr : a ≤ r) (hf : ∀ x ∈ Icc a r, 1 / 4 ≤ g x) :
    |w.v r| ≤ 4 * k * r := by
  have ha₀ := hg.radius_pos ha
  have hr₀ := ha₀.trans_le hr
  have hd (x : ℝ) (hx : x ∈ Icc a r) :
      HasDerivAt (fun y => y ^ 2 * w.v y) (-(k * x ^ 2 * w.u x) / g x) x :=
    w.dflux (ha.trans_le hx.1)
  have he (x : ℝ) (hx : x ∈ Icc a r) : |-(k * x ^ 2 * w.u x) / g x| ≤ 4 * k * r ^ 2 := by
    have hu := (hw.component_bounds hg ha hx.1).1
    have hx₀ := ha₀.trans_le hx.1
    have hg₀ := hg.pos (ha.trans_le hx.1)
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (mul_pos hk (sq_pos_of_pos hx₀)),
      abs_of_pos hg₀, div_le_iff₀ hg₀]
    calc
      _ ≤ k * x ^ 2 := mul_le_of_le_one_right (by positivity) hu
      _ ≤ k * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hx.2 2) hk.le
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left (hf x hx)
          (mul_pos hk (sq_pos_of_pos hr₀)).le]
  have hi := increment_bound hr hd he
  rw [hw.2, mul_zero, sub_zero, abs_mul, abs_of_pos (sq_pos_of_pos hr₀)] at hi
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr₀)
  exact hi.trans (by nlinarith only [mul_nonneg (mul_pos hk (sq_pos_of_pos hr₀)).le ha₀.le])

private def freeProjection (w : Wave g k (Ioi t)) (r x : ℝ) : ℝ :=
  x * w.u x * cos (k * (r - x)) + (w.u x / k + x * w.v x) * sin (k * (r - x))

private def defect (w : Wave g k (Ioi t)) (r x : ℝ) : ℝ :=
  (1 / g x - 1) * (k * x * w.v x * cos (k * (r - x)) +
     (w.v x - k * x * w.u x) * sin (k * (r - x)))

private theorem dprojection (w : Wave g k (Ioi t)) (hg : Speed g t) (hk : 0 < k)
    {x : ℝ} (hx : t < x) (r : ℝ) :
    HasDerivAt (freeProjection w r) (defect w r x) x := by
  have hx₀ := hg.radius_pos hx
  have h₀ := hg.pos hx
  have hd := ((hasDerivAt_id' x).const_sub r).const_mul k
  refine ((((hasDerivAt_id' x).fun_mul (w.du hx)).fun_mul hd.cos).fun_add
    ((((w.du hx).div_const k).fun_add ((hasDerivAt_id' x).fun_mul
      (w.dv hx hx₀))).fun_mul hd.sin)).congr_deriv ?_
  unfold defect
  field_simp
  ring

private theorem defect_bound (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hm : 0 ≤ m) (hf : ∀ x ∈ Icc a r, 1 / 4 ≤ g x)
    (hmass : ∀ x ∈ Icc a r, x * (1 - g x) ≤ m) {x : ℝ} (hx : x ∈ Icc a r) :
    |defect w r x| ≤ 24 * m * k := by
  have hx₀ := hg.radius_pos (ha.trans_le hx.1)
  have h₀ := hg.pos (ha.trans_le hx.1)
  have h₁ := hg.le (ha.trans_le hx.1)
  have hl : 0 ≤ 1 / g x - 1 := sub_nonneg.mpr ((le_div_iff₀ h₀).mpr (by linarith))
  have hd : 1 / g x - 1 ≤ 4 * m / x := by
    field_simp
    nlinarith only [hmass x hx, mul_le_mul_of_nonneg_left (hf x hx) hm]
  have hxu := hw.component_bounds hg ha hx.1
  have hxv := hw.velocity_bound hg hk ha hx.1 (fun y hy => hf y ⟨hy.1, hy.2.trans hx.2⟩)
  let d := k * (r - x)
  have hb₁ : |k * x * w.v x * cos d| ≤ k * x := by
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos hk hx₀)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (by positivity) hxu.2)
  have hb₂ : |(w.v x - k * x * w.u x) * sin d| ≤ 5 * k * x := by
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
    have he : |k * x * w.u x| ≤ k * x := by
      rw [abs_mul, abs_of_pos (mul_pos hk hx₀)]
      exact mul_le_of_le_one_right (by positivity) hxu.1
    exact (abs_sub _ _).trans (by linarith)
  unfold defect
  rw [abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul hd ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)) (abs_nonneg _)
    (by positivity)).trans ?_
  field_simp
  linarith

/-- Uniform in the detailed speed profile inside the cut. -/
theorem flat_error (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (har : a ≤ r) (hm : 0 ≤ m) (hf : ∀ x ∈ Icc a r, 1 / 4 ≤ g x)
    (hmass : ∀ x ∈ Icc a r, x * (1 - g x) ≤ m) :
    |w.u r - sinc (k * r)| ≤ 24 * m * k + 2 * a / r := by
  have ha₀ := hg.radius_pos ha
  have hr₀ := ha₀.trans_le har
  have he := increment_bound (f := freeProjection w r) (f' := defect w r) har
    (fun _ hx => dprojection w hg hk (ha.trans_le hx.1) r)
    (fun _ hx => hw.defect_bound hg hk ha hm hf hmass hx)
  simp only [freeProjection, sub_self, mul_zero, sin_zero, cos_zero, add_zero, hw.1,
    hw.2, mul_one] at he
  have hcos : |a * cos (k * (r - a))| ≤ a := by
    rw [abs_mul, abs_of_pos ha₀]
    exact mul_le_of_le_one_right ha₀.le (abs_cos_le_one _)
  have hsin := abs_sin_sub_sin_le (k * (r - a)) (k * r)
  rw [show k * (r - a) - k * r = -(k * a) by ring, abs_neg, abs_of_pos (mul_pos hk ha₀)] at hsin
  have hsi : |1 / k * sin (k * (r - a)) - 1 / k * sin (k * r)| ≤ a := by
    rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hk), one_div, inv_mul_le_iff₀ hk]
    exact hsin
  rw [sinc_of_ne_zero (mul_pos hk hr₀).ne', ← mul_le_mul_iff_right₀ hr₀,
    ← abs_of_pos hr₀, ← abs_mul, abs_of_pos hr₀]
  rw [show r * (w.u r - sin (k * r) / (k * r)) = r * w.u r - 1 / k * sin (k * r)
    by field_simp,
    show r * (24 * m * k + 2 * a / r) = 24 * m * k * r + 2 * a by field_simp]
  rw [abs_le] at he hcos hsi ⊢
  constructor <;> nlinarith only [he.1, he.2, hcos.1, hcos.2, hsi.1, hsi.2,
    mul_nonneg (mul_nonneg hm hk.le) ha₀.le]

end Reflecting

namespace Schwarzschild

theorem flat_limit {m a : ℕ → ℝ} {k r : ℝ}
    (w : ∀ n, Wave (schwarzschild (m n)) k (Ioi (m n)))
    (hw : ∀ n, Reflecting (w n) (a n)) (hm : ∀ n, 0 ≤ m n)
    (ha : ∀ n, m n < a n) (hs : ∀ n, 4 * m n ≤ 3 * a n)
    (ht : Tendsto a atTop (𝓝 0)) (hk : 0 < k) (hr : 0 < r) :
    Tendsto (fun n => (w n).u r) atTop (𝓝 (sinc (k * r))) := by
  have hu : Tendsto m atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht hm (fun n => (ha n).le)
  have he := ((hu.const_mul 24).mul_const k).add ((ht.const_mul 2).div_const r)
  simp only [mul_zero, zero_mul, zero_div, add_zero] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ht.eventually_lt_const hr] with n hn
  rw [Real.norm_eq_abs]
  apply (hw n).flat_error (speed (hm n)) hk (ha n) hn.le (hm n)
  · intro x hx
    have hx₀ := ((hm n).trans_lt (ha n)).trans_le hx.1
    unfold schwarzschild
    field_simp
    linarith [hs n, hx.1]
  · intro x hx
    have hx₀ := ((hm n).trans_lt (ha n)).trans_le hx.1
    unfold schwarzschild
    field_simp
    linarith

end Schwarzschild

end HawkingRadiation.Transfer
