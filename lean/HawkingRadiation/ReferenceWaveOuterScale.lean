import HawkingRadiation.ReferenceWaveRegular

/-! # The finite profile at the shrinking Schwarzschild wall

In the radial variable y = r/t the integrated flux, divided by t,
has a nontrivial static limit. A second integration gives the field
deficit divided by t².
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer

theorem derivative_limit {a b M : ℝ} {F G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hm : 0 ≤ M)
    (h : ∀ᶠ n in atTop, ContinuousOn (G n) (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivAt (F n) (G n x) x ∧ |G n x| ≤ M)
    (hg : ∀ x ∈ Icc a b, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => F n b - F n a) atTop (𝓝 (∫ x in a..b, g x)) := by
  have hh : Tendsto (fun n => ∫ x in a..b, G n x) atTop (𝓝 (∫ x in a..b, g x)) := by
    rw [intervalIntegral.integral_of_le hab]
    refine slide measurableSet_Ioc (C := fun _ => M)
      (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)) measurableSet_Ioc
      (Set.Subset.refl _) ?_ (fun _ _ => hm) (.of_forall fun _ => .of_forall fun _ => Iff.rfl)
      (fun _ hx => hg _ (Ioc_subset_Icc_self hx))
    exact h.mono fun _ hn => ⟨hab,Set.Subset.refl _,hn.1,fun _ hx =>
      (hn.2 _ (Ioc_subset_Icc_self hx)).2⟩
  apply hh.congr'
  filter_upwards [h] with n hn
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rw [uIcc_of_le hab]; exact fun _ hx => (hn.2 _ hx).1)
    (hn.1.intervalIntegrable_of_Icc hab)

namespace Outer

def velocity0 (m k y : ℝ) :=
  (∫ x in (12:ℝ)..y, -(k*x^2)/schwarzschild m x)/y^2

def field0 (m k y : ℝ) :=
  ∫ x in (12:ℝ)..y, k*velocity0 m k x/schwarzschild m x

def density0 (m k y : ℝ) :=
  (3-4*m/y)*(-(field0 m k y)*2)/y^2-k^2

structure Track {t μ : ℕ → ℝ} {k : ℝ}
    (w : ∀ n, Wave (schwarzschild (t n*μ n)) k (Ioi (t n*μ n))) (m : ℝ) : Prop where
  cut : ∀ n, Cut (w n) (t n*12)
  time : ∀ n, 0 < t n
  cold : Tendsto t atTop (𝓝 0)
  mass : Tendsto μ atTop (𝓝 m)

variable {t μ : ℕ → ℝ} {k x y m r : ℝ}
  {w : ∀ n, Wave (schwarzschild (t n*μ n)) k (Ioi (t n*μ n))}

namespace Track
variable (h : Track w m)
include h

theorem positive : 0 < k := (h.cut 0).positive

theorem radius (n : ℕ) (hx : 12 ≤ x) : t n*μ n < t n*x :=
  (h.cut n).inside.trans_le (mul_le_mul_of_nonneg_left hx (h.time n).le)

theorem speed_eq (n : ℕ) (x : ℝ) :
    schwarzschild (t n*μ n) (t n*x) = schwarzschild (μ n) x := by
  have ht := h.time n
  unfold schwarzschild
  rw [mul_div_mul_left _ _ ht.ne']

theorem floor (n : ℕ) (hx : 12 ≤ x) : 1/2 ≤ schwarzschild (μ n) x := by
  rw [← h.speed_eq n]
  exact (h.cut n).floor (mul_le_mul_of_nonneg_left hx (h.time n).le)

theorem limit_floor (hx : 12 ≤ x) : 0 < schwarzschild m x := by
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (ge_of_tendsto ((h.mass.div_const x).const_sub 1) (.of_forall fun n => h.floor n hx))

theorem start_field (hx : 12 ≤ x) :
    Tendsto (fun n => (w n).u (t n*x)) atTop (𝓝 1) := by
  have hh := ((h.cold.mul_const x).pow 2).const_mul (k^2)
  norm_num at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with n
  rw [Real.dist_eq]
  exact (h.cut n).field (mul_le_mul_of_nonneg_left hx (h.time n).le)

theorem start_velocity (hy : 12 ≤ y) :
    Tendsto (fun n => (w n).v (t n*y)/t n) atTop (𝓝 (velocity0 m k y)) := by
  let F (n : ℕ) (x : ℝ) := (t n*x)^2*(w n).v (t n*x)/t n^3
  let G (n : ℕ) (x : ℝ) := -(k*x^2*(w n).u (t n*x))/schwarzschild (μ n) x
  have hk := h.positive
  have hh : Tendsto (fun n => F n y-F n 12) atTop
      (𝓝 (∫ x in (12:ℝ)..y, -(k*x^2)/schwarzschild m x)) := by
    refine derivative_limit (G := G) (M := 2*k*y^2) hy (by positivity) ?_ ?_
    · filter_upwards with n
      have ht := h.time n
      have hd (x : ℝ) (hx : x ∈ Icc (12:ℝ) y) :
          HasDerivAt (fun z => (w n).u (t n*z))
            (k*(w n).v (t n*x)/schwarzschild (t n*μ n) (t n*x)*t n) x :=
        by simpa only [mul_one] using! ((w n).du (h.radius n hx.1)).comp x ((hasDerivAt_id' x).const_mul (t n))
      constructor
      · intro x hx
        have hx' : 0 < x := by linarith [hx.1]
        have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.floor n hx.1)
        have hc := (hd _ hx).continuousAt
        unfold G
        apply ContinuousAt.continuousWithinAt
        exact ((continuousAt_const.mul (continuousAt_id.pow 2)).mul hc).neg.div
          (continuousAt_const.sub (continuousAt_const.div continuousAt_id hx'.ne')) hg.ne'
      intro x hx
      have hu := h.radius n hx.1
      have hv := h.floor n hx.1
      have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hv
      have hx' : 0 < x := by linarith [hx.1]
      constructor
      · apply ((((w n).dflux hu).comp x ((hasDerivAt_id' x).const_mul (t n))).div_const
          (t n^3)).congr_deriv
        unfold G
        rw [h.speed_eq n]
        field_simp
      unfold G
      rw [abs_div,abs_of_pos hg,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < k*x^2)]
      have hh := ((h.cut n).wall.component_bounds (Schwarzschild.speed (h.cut n).mass)
        (h.cut n).inside (mul_le_mul_of_nonneg_left hx.1 ht.le)).1
      exact (div_le_div₀ (by positivity)
        ((mul_le_of_le_one_right (by positivity) hh).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hx'.le hx.2 2) hk.le)) (by norm_num : (0:ℝ)<1/2) hv).trans_eq
            (by ring)
    intro x hx
    have hu := ((h.start_field hx.1).const_mul (k*x^2)).neg.div ((h.mass.div_const x).const_sub 1)
      (h.limit_floor hx.1).ne'
    rw [mul_one] at hu
    exact hu
  apply (hh.div_const (y^2)).congr'
  filter_upwards with n
  have hy' : 0 < y := by linarith
  have ht := h.time n
  unfold F
  rw [(h.cut n).wall.2,mul_zero,zero_div,sub_zero]
  field_simp

theorem start_variation (hy : 12 ≤ y) :
    Tendsto (fun n => ((w n).u (t n*y)-1)/t n^2) atTop (𝓝 (field0 m k y)) := by
  let F (n : ℕ) (x : ℝ) := (w n).u (t n*x)/t n^2
  let G (n : ℕ) (x : ℝ) := k*((w n).v (t n*x)/t n)/schwarzschild (μ n) x
  have hk := h.positive
  have hy' : 0 < y := by linarith
  have hh : Tendsto (fun n => F n y-F n 12) atTop (𝓝 (field0 m k y)) := by
    refine derivative_limit (G := G) (M := 8*k^2*y) hy (by positivity) ?_ ?_
    · filter_upwards with n
      have ht := h.time n
      constructor
      · intro x hx
        have hx' : 0 < x := by linarith [hx.1]
        have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.floor n hx.1)
        have hc := ((w n).dv (h.radius n hx.1) (mul_pos ht hx')).continuousAt.comp
          (f := fun z => t n*z) (x := x) (by fun_prop)
        apply ContinuousAt.continuousWithinAt
        exact (continuousAt_const.mul (hc.div_const (t n))).div
          (continuousAt_const.sub (continuousAt_const.div continuousAt_id hx'.ne')) hg.ne'
      intro x hx
      have hv := h.floor n hx.1
      have hg := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hv
      constructor
      · apply ((((w n).du (h.radius n hx.1)).comp x
          ((hasDerivAt_id' x).const_mul (t n))).div_const (t n^2)).congr_deriv
        unfold G
        rw [h.speed_eq n]
        field_simp
      have hu := (h.cut n).wall.velocity_bound (Schwarzschild.speed (h.cut n).mass) hk
        (h.cut n).inside (mul_le_mul_of_nonneg_left hx.1 ht.le) (fun _ hz =>
          (by norm_num : (1:ℝ)/4 ≤ 1/2).trans ((h.cut n).floor hz.1))
      have he : |(w n).v (t n*x)/t n| ≤ 4*k*y := by
        rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
        exact hu.trans (by linarith only [mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 4*k*t n by positivity)])
      unfold G
      rw [abs_div,abs_of_pos hg,abs_mul,abs_of_pos hk]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he hk.le)
        (by norm_num : (0:ℝ)<1/2) hv).trans_eq (by ring)
    intro x hx
    exact ((h.start_velocity hx.1).const_mul k).div ((h.mass.div_const x).const_sub 1)
      (h.limit_floor hx.1).ne'
  apply hh.congr'
  filter_upwards with n
  unfold F
  rw [(h.cut n).wall.1,sub_div]

end Track

end Outer
end HawkingRadiation.ReferenceWave
