import HawkingRadiation.ReferenceWaveOuterScale

/-! # First variation at fixed positive Schwarzschild radius

Project the two field components by a free rotation and differentiate.
There is no surviving initial-data term after division by t.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

def velocity1 (k x : ℝ) :=
  (∫ y in (0:ℝ)..x, -(k*y^2*sinc (k*y)))/x^2

def rotated (k r x R S : ℝ) :=
  k*x*R*cos (k*(r-x))+(R-k*S)*sin (k*(r-x))

def field1 (m k r : ℝ) :=
  m*(∫ x in (0:ℝ)..r, rotated k r x (velocity1 k x/x) (sinc (k*x)))/r

def density1 (m k r : ℝ) :=
  (-(3*field1 m k r*(sinc (k*r)+sinc (k*r))) - 4*m/r*(1-sinc (k*r)^2))/r^2

variable {t μ : ℕ → ℝ} {k x y m r : ℝ}
  {w : ∀ n, Wave (schwarzschild (t n*μ n)) k (Ioi (t n*μ n))}

namespace Track
variable (h : Track w m)
include h

theorem shrinking : Tendsto (fun n => t n*12) atTop (𝓝 0) := by
  simpa only [zero_mul] using h.cold.mul_const 12

theorem light : Tendsto (fun n => t n*μ n) atTop (𝓝 0) := by
  simpa only [zero_mul] using h.cold.mul h.mass

theorem fixed_field (hx : 0 < x) :
    Tendsto (fun n => (w n).u x) atTop (𝓝 (sinc (k*x))) :=
  Schwarzschild.flat_limit w (fun n => (h.cut n).wall) (fun n => (h.cut n).mass)
    (fun n => (h.cut n).inside) (fun n => by linarith [(h.cut n).mass,(h.cut n).gap])
      h.shrinking h.positive hx

theorem fixed_velocity (hr : 0 < r) :
    Tendsto (fun n => (w n).v r) atTop (𝓝 (velocity1 k r)) := by
  let G (n : ℕ) (x : ℝ) := -(k*x^2*(w n).u x)/schwarzschild (t n*μ n) x
  have hk := h.positive
  have hc (n : ℕ) : ContinuousOn (G n) (Icc (t n*12) r) := by
    intro x hx
    have hu := (h.cut n).inside.trans_le hx.1
    have hv := (h.cut n).pos.trans_le hx.1
    have hg := Schwarzschild.speed (h.cut n).mass
    apply ContinuousAt.continuousWithinAt
    exact (((continuousAt_const.mul (continuousAt_id.pow 2)).mul
      ((w n).du hu).continuousAt).neg.div (hg.diff hu).continuousAt (hg.pos hu).ne')
  have hh : Tendsto (fun n => ∫ x in t n*12..r, G n x) atTop
      (𝓝 (∫ x in (0:ℝ)..r, -(k*x^2*sinc (k*x)))) := by
    refine move_left hr.le (M := 2*k*r^2) (by positivity) h.shrinking ?_ ?_
    · filter_upwards [h.shrinking.eventually_lt_const hr] with n hn
      refine ⟨(h.cut n).pos.le,hn.le,hc n,?_⟩
      intro x hx
      have hv := (h.cut n).floor hx.1.le
      have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hv
      have hx' := (h.cut n).pos.trans hx.1
      unfold G
      rw [abs_div,abs_of_pos hg,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < k*x^2)]
      have hh := ((h.cut n).wall.component_bounds (Schwarzschild.speed (h.cut n).mass)
        (h.cut n).inside hx.1.le).1
      exact (div_le_div₀ (by positivity)
        ((mul_le_of_le_one_right (by positivity) hh).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx'.le hx.2 2) hk.le)) (by norm_num : (0:ℝ)<1/2) hv).trans_eq
            (by ring)
    intro x hx
    have hu := (h.light.div_const x).const_sub 1
    rw [zero_div,sub_zero] at hu
    have hv := ((h.fixed_field hx.1).const_mul (k*x^2)).neg.div hu one_ne_zero
    rw [div_one] at hv
    exact hv
  apply (hh.div_const (r^2)).congr'
  filter_upwards [h.shrinking.eventually_lt_const hr] with n hn
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x^2*(w n).v x) (f' := G n)
    (by rw [uIcc_of_le hn.le]; exact fun x hx => (w n).dflux ((h.cut n).inside.trans_le hx.1))
    ((hc n).intervalIntegrable_of_Icc hn.le)
  rw [he,(h.cut n).wall.2,mul_zero,sub_zero,mul_div_cancel_left₀ _ (sq_pos_of_pos hr).ne']

def forcing (w : Wave (schwarzschild m) k (Ioi m)) (r x : ℝ) :=
  rotated k r x (w.v x/(x-m)) (x*w.u x/(x-m))

theorem continuous_forcing (n : ℕ) (r : ℝ) :
    ContinuousOn (forcing (w n) r) (Icc (t n*12) r) := by
  intro x hx
  have hu := (h.cut n).inside.trans_le hx.1
  have hv := (h.cut n).pos.trans_le hx.1
  have hd := sub_pos.mpr hu
  have hc := ((w n).du hu).continuousAt
  have he := ((w n).dv hu hv).continuousAt
  unfold forcing rotated
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

theorem forcing_bound (n : ℕ) (hx : t n*12 ≤ x) (r : ℝ) :
    |forcing (w n) r x| ≤ 12*k := by
  have hk := h.positive
  have hp := (h.cut n).pos.trans_le hx
  have hd := sub_pos.mpr ((h.cut n).inside.trans_le hx)
  have hc := (h.cut n).wall.component_bounds (Schwarzschild.speed (h.cut n).mass)
    (h.cut n).inside hx
  have hv := (h.cut n).wall.velocity_bound (Schwarzschild.speed (h.cut n).mass) hk
    (h.cut n).inside hx (fun _ hz =>
      (by norm_num : (1:ℝ)/4 ≤ 1/2).trans ((h.cut n).floor hz.1))
  have hg := (h.cut n).diff hx
  have he : |k*x*((w n).v x/(x-t n*μ n))| ≤ 2*k := by
    rw [abs_mul,abs_of_pos (mul_pos hk hp),abs_div,abs_of_pos hd,← mul_div_assoc,div_le_iff₀ hd]
    linarith only [mul_le_of_le_one_right (mul_pos hk hp).le hc.2,
      mul_le_mul_of_nonneg_left hg hk.le]
  have hu : |(w n).v x/(x-t n*μ n)| ≤ 8*k := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [hv,mul_le_mul_of_nonneg_left hg hk.le]
  have hh : |k*(x*(w n).u x/(x-t n*μ n))| ≤ 2*k := by
    rw [abs_mul,abs_of_pos hk,abs_div,abs_of_pos hd,abs_mul,abs_of_pos hp,← mul_div_assoc,
      div_le_iff₀ hd,← mul_assoc k]
    linarith only [mul_le_of_le_one_right (mul_pos hk hp).le hc.1,
      mul_le_mul_of_nonneg_left hg hk.le]
  unfold forcing rotated
  refine (abs_add_le ..).trans ?_
  rw [abs_mul _ (cos _),abs_mul _ (sin _)]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans he)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      ((abs_sub ..).trans (add_le_add hu hh)))).trans_eq (by ring)

theorem forcing_limit (hr : 0 < r) :
    Tendsto (fun n => ∫ x in t n*12..r, forcing (w n) r x) atTop
      (𝓝 (∫ x in (0:ℝ)..r, rotated k r x (velocity1 k x/x) (sinc (k*x)))) := by
  have hk := h.positive
  refine move_left hr.le (M := 12*k) (by positivity) h.shrinking ?_ ?_
  · filter_upwards [h.shrinking.eventually_lt_const hr] with n hn
    exact ⟨(h.cut n).pos.le,hn.le,h.continuous_forcing n r,
      fun x hx => h.forcing_bound n hx.1.le r⟩
  intro x hx
  have hp := hx.1
  have hd := h.light.const_sub x
  rw [sub_zero] at hd
  have hu := (h.fixed_velocity hp).div hd hp.ne'
  have hv := ((h.fixed_field hp).const_mul x).div hd hp.ne'
  rw [mul_div_cancel_left₀ _ hp.ne'] at hv
  exact ((hu.const_mul (k*x)).mul_const (cos (k*(r-x)))).add
    ((hu.sub (hv.const_mul k)).mul_const (sin (k*(r-x))))

theorem initial_limit (hr : 0 < r) :
    Tendsto (fun n => (project (w n) r (t n*12)-r*sinc (k*r))/t n) atTop (𝓝 0) := by
  let F (z : ℝ) := z*cos (k*(r-z)) + 1/k*sin (k*(r-z))
  have hk := h.positive
  have hd := ((hasDerivAt_id' (0:ℝ)).const_sub r).const_mul k
  have hu : HasDerivAt F 0 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).fun_mul hd.cos).fun_add (hd.sin.const_mul (1/k))).congr_deriv
    field_simp
    ring
  have ht := tendsto_nhdsWithin_iff.mpr ⟨h.shrinking,
    Eventually.of_forall (fun n => show t n*12 ∈ Ioi (0:ℝ) from (h.cut n).pos)⟩
  have hh := (hu.tendsto_slope_zero_right.comp ht).mul_const 12
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards with n
  have hp := h.time n
  have he : F 0 = r*sinc (k*r) := by
    simp only [F,zero_mul,zero_add,sub_zero,sinc_of_ne_zero (mul_pos hk hr).ne']
    field_simp
  rw [Function.comp_apply,smul_eq_mul,he,zero_add]
  simp only [project,(h.cut n).wall.1,(h.cut n).wall.2,mul_one,mul_zero,add_zero,F]
  field_simp

theorem variation (hr : 0 < r) :
    Tendsto (fun n => ((w n).u r-sinc (k*r))/t n) atTop (𝓝 (field1 m k r)) := by
  have hh := ((h.mass.mul (h.forcing_limit hr)).add (h.initial_limit hr)).div_const r
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [h.shrinking.eventually_lt_const hr] with n hn
  have ht := h.time n
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := project (w n) r) (f' := fun x => (t n*μ n)*forcing (w n) r x)
    (by rw [uIcc_of_le hn.le]; exact fun x hx => (h.cut n).dproject hx.1 r)
    (((h.continuous_forcing n r).intervalIntegrable_of_Icc hn.le).const_mul _)
  rw [intervalIntegral.integral_const_mul,
    show project (w n) r r = r*(w n).u r by simp [project]] at he
  field_simp
  linarith only [he]

end Track

end HawkingRadiation.ReferenceWave.Outer
