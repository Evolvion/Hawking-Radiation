import HawkingRadiation.AngularFeasible

/-! # Smooth outer shell with an arbitrary prescribed mass -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

/-- The lapse and the speed undergo the same change of scale on the
part of the exterior that precedes the shell. -/
structure Inside (e E : Exterior) (R α : ℝ) : Prop where
  large : 7 < R
  positive : 0 < α
  unit : α ≤ 1
  temp : E.τ = α*e.τ
  metric : ∀ r ∈ Icc 1 R, E.A r = α*e.A r ∧ E.g r = α*e.g r

namespace Shell

def rise (b R r : ℝ) := b*smoothTransition (r-R)

def rate (m b R r : ℝ) := deriv (rise b R) r/(2*(r-m-rise b R r))

def shift (m b R r : ℝ) := ∫ x in (R+1)..r, rate m b R x

def lapse (m b R r : ℝ) := exp (shift m b R r)

structure Parameters (e : Exterior) (m b R : ℝ) : Prop where
  vacuum : ∀ r, 7 ≤ r → e.M r = m ∧ e.A r = 1 ∧ e.E r = 0 ∧ e.P r = 0 ∧ e.S r = 0
  mass : 0 < b
  distant : 7 < R
  spare : 2*(m+b) ≤ R

variable {e : Exterior} {m b R r : ℝ}

lemma smooth_rise (b R : ℝ) : ContDiff ℝ ∞ (rise b R) := by
  unfold rise
  fun_prop

lemma smooth_deriv (b R : ℝ) : ContDiff ℝ ∞ (deriv (rise b R)) :=
  (contDiff_infty_iff_deriv.mp (smooth_rise b R)).2

lemma left (hr : r < R) : rise b R r = 0 ∧ deriv (rise b R) r = 0 := by
  have he : rise b R =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hr] with x hx
    rw [rise,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le),mul_zero]
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const _ _)⟩

lemma right (hr : R+1 < r) : rise b R r = b ∧ deriv (rise b R) r = 0 := by
  have he : rise b R =ᶠ[𝓝 r] fun _ => b := by
    filter_upwards [lt_mem_nhds hr] with x hx
    rw [rise,smoothTransition.one_of_one_le (by linarith),mul_one]
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const _ _)⟩

variable (h : Parameters e m b R)
include h

lemma m_pos : 0 < m := by
  rw [← (h.vacuum 7 le_rfl).1]
  exact zero_lt_one.trans_le (e.mass_ge_one (by norm_num))

lemma rise_bounds (r : ℝ) : rise b R r ∈ Icc 0 b :=
  ⟨mul_nonneg h.mass.le (smoothTransition.nonneg _),
   mul_le_of_le_one_right h.mass.le (smoothTransition.le_one _)⟩

lemma deriv_pos (r : ℝ) : 0 ≤ deriv (rise b R) r := by
  have hm : Monotone (rise b R) := fun _ _ he =>
    mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) h.mass.le
  exact hm.deriv_nonneg

lemma far (hr : R ≤ r) : R ≤ 2*(r-m-rise b R r) := by
  linarith [h.spare,(rise_bounds h r).2]

lemma smooth_rate : ContDiff ℝ ∞ (rate m b R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x R with hx|hx
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [rate,(left hy).2,zero_div]
  refine ((smooth_deriv b R).contDiffAt).div
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).sub (smooth_rise b R).contDiffAt)) ?_
  exact ne_of_gt (by linarith [far h hx,h.distant])

lemma smooth_shift : ContDiff ℝ ∞ (shift m b R) := by
  have hc := (smooth_rate h).continuous
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun u => (hc.integral_hasStrictDerivAt (R+1) u).hasDerivAt.differentiableAt,
    by rw [show deriv (shift m b R) = rate m b R from
        funext (Continuous.deriv_integral _ hc (R+1))]; exact smooth_rate h⟩

lemma dshift (r : ℝ) : HasDerivAt (shift m b R) (rate m b R r) r :=
  ((smooth_rate h).continuous.integral_hasStrictDerivAt (R+1) r).hasDerivAt

lemma shift_left (hr : r ≤ R) : shift m b R r = shift m b R 1 := by
  have hc := (smooth_rate h).continuous
  have he (x : ℝ) (hx : x ≤ R) : shift m b R x = shift m b R R := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (R+1) x) (hc.intervalIntegrable x R)
    have hz : (∫ y in x..R, rate m b R y) = 0 := by
      rw [intervalIntegral.integral_of_le hx,integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero
        (fun y hy => by rw [rate,(left hy.2).2,zero_div])
    rw [hz,add_zero] at hh
    exact hh
  exact (he _ hr).trans (he 1 (by linarith [h.distant])).symm

omit h in
lemma shift_right (hr : R+1 < r) : shift m b R r = 0 := by
  have he : ∀ x ∈ Ioc (R+1) r, rate m b R x = 0 :=
    fun x hx => by rw [rate,(right hx.1).2,zero_div]
  rw [shift,intervalIntegral.integral_of_le hr.le]
  exact setIntegral_eq_zero_of_forall_eq_zero he

lemma bounds : 1-b/R ≤ lapse m b R 1 ∧ lapse m b R 1 ≤ 1 := by
  have hR : 0 < R := by linarith [h.distant]
  have hn (r : ℝ) : 0 ≤ rate m b R r ∧ rate m b R r ≤ deriv (rise b R) r/R := by
    rcases lt_or_ge r R with hr|hr
    · simp [rate,(left hr).2]
    have he := far h hr
    exact ⟨div_nonneg (deriv_pos h _) (hR.le.trans he),
      div_le_div_of_nonneg_left (deriv_pos h _) hR he⟩
  have hm := Transfer.mono_of_deriv (f := shift m b R) (convex_univ (𝕜 := ℝ))
    (fun r _ => ⟨_,dshift h r,(hn r).1⟩)
  have ha := Transfer.anti_of_deriv (f := fun x => shift m b R x-rise b R x/R)
    (convex_univ (𝕜 := ℝ)) (fun r _ => ⟨_,(dshift h r).fun_sub
      ((((smooth_rise b R).differentiable (by simp) r).hasDerivAt).div_const R),
      sub_nonpos.mpr (hn r).2⟩)
  have hu : 1 ≤ R+2 := by linarith
  have hv : R+1 < R+2 := by linarith
  have h₁ := hm (mem_univ _) (mem_univ _) hu
  have h₂ := ha (mem_univ _) (mem_univ _) hu
  dsimp only at h₂
  rw [shift_right hv] at h₁ h₂
  rw [(right hv).1,(left (show 1 < R by linarith [h.distant])).1] at h₂
  rw [zero_div] at h₂
  unfold lapse
  exact ⟨by linarith [add_one_le_exp (shift m b R 1)],exp_le_one_iff.mpr h₁⟩

end Shell
end HawkingRadiation.Freedom
