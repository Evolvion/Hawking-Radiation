import HawkingRadiation.TransitionRatios

/-! # Stability of the incoming reflection coefficient

A determinant of two waves removes both arbitrary horizon phases.
Its derivative contains only the difference in optical densities.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response
open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r E : ℝ}
variable {Q : Solution g k (Ioi t)} {R : Solution h k (Ioi t)}

def waveDet (Q : Solution g k (Ioi t)) (R : Solution h k (Ioi t)) (x : ℝ) :=
  rightWave Q x*leftWave R x - rightWave R x*leftWave Q x

def waveRate (Q : Solution g k (Ioi t)) (R : Solution h k (Ioi t)) (x : ℝ) :=
  Complex.I * (k:ℂ) * ((1/g x - 1/h x : ℝ) : ℂ) *
    (rightWave Q x*leftWave R x + rightWave R x*leftWave Q x)

theorem waveDet_deriv (Q : Solution g k (Ioi t)) (R : Solution h k (Ioi t))
    (ht : 0 < t) (hr : t < r) : HasDerivAt (waveDet Q R) (waveRate Q R r) r := by
  refine (((rightWave_deriv Q ht.le hr).fun_mul (leftWave_deriv R ht.le hr)).fun_sub
    ((rightWave_deriv R ht.le hr).fun_mul (leftWave_deriv Q ht.le hr))).congr_deriv ?_
  unfold waveRate
  push_cast
  ring

theorem waveRate_norm (Q : Solution g k (Ioi t)) (R : Solution h k (Ioi t)) (hk : 0 < k)
    (r : ℝ) : ‖waveRate Q R r‖ ≤ k * |1/h r - 1/g r| *
      (‖rightWave Q r‖*‖leftWave R r‖ + ‖rightWave R r‖*‖leftWave Q r‖) := by
  rw [waveRate,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg hk.le,Real.norm_eq_abs,abs_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_mul] using norm_add_le (rightWave Q r*leftWave R r)
    (rightWave R r*leftWave Q r)

private theorem inner_det_zero (hi : Incoming Q) (hj : Incoming R) (ht : 0 < t) :
    Tendsto (fun x => ‖waveDet Q R x‖) (𝓝[>] t) (𝓝 0) := by
  obtain ⟨hl,hr⟩ := incoming_parts hi ht
  obtain ⟨hl',hr'⟩ := incoming_parts hj ht
  have hh := (hr.mul hl').add (hr'.mul hl)
  rw [zero_mul,add_zero] at hh
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hh
  simpa only [norm_mul,waveDet] using norm_sub_le (rightWave Q x*leftWave R x)
    (rightWave R x*leftWave Q x)

private theorem inner_det (ht : 0 < t) (hk : 0 < k) (hr : t < r)
    (hi : Incoming Q) (hj : Incoming R) (he : 0 ≤ E)
    (hd : ∀ x, t < x → |1/h x - 1/g x| ≤ E / x) :
    ‖waveDet Q R r‖ ≤ k*r^2*E := by
  have hb (x : ℝ) (hx : t < x) : ‖waveRate Q R x‖ ≤ k*(2*x)*E := by
    obtain ⟨_,h₁,h₂⟩ := inner_size hi ht hx
    obtain ⟨_,h₃,h₄⟩ := inner_size hj ht hx
    have hp := ht.trans hx
    refine (waveRate_norm Q R hk x).trans ?_
    have hs := add_le_add (mul_le_mul h₂ h₃ (norm_nonneg _) hp.le)
      (mul_le_mul h₄ h₁ (norm_nonneg _) hp.le)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd x hx) hk.le)
      hs (by positivity) (by positivity)).trans ?_
    field_simp
    linarith
  have hh := (inner_det_zero hi hj ht).add_const (k*r^2*E)
  rw [zero_add] at hh
  refine ge_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with a ha har
  change t < a at ha
  change a < r at har
  have hB (x : ℝ) : HasDerivAt (fun y => ‖waveDet Q R a‖+k*y^2*E) (k*(2*x)*E) x := by
    simpa using (((((hasDerivAt_id' x).fun_pow 2).const_mul k).mul_const E).const_add
      ‖waveDet Q R a‖)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := waveDet Q R) (f' := waveRate Q R) (a := a) (b := r)
    (B := fun y => ‖waveDet Q R a‖+k*y^2*E) (B' := fun x => k*(2*x)*E)
    (fun _ hx => (waveDet_deriv Q R ht (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => (waveDet_deriv Q R ht (ha.trans_le hx.1)).hasDerivWithinAt)
    (le_add_of_nonneg_right (by positivity)) hB
    (fun _ hx => hb _ (ha.trans_le hx.1)) (right_mem_Icc.mpr har.le)

theorem inner_stable (ht : 0 < t) (hk : 0 < k) (hr : t < r)
    (hi : Incoming Q) (hj : Incoming R) (he : 0 ≤ E)
    (hd : ∀ x, t < x → |1/h x - 1/g x| ≤ E / x) :
    ‖innerRatio Q r - innerRatio R r‖ ≤ (k*r^2/t^2)*E := by
  have h₁ := (inner_size hi ht hr).1
  have h₂ := (inner_size hj ht hr).1
  have h₃ := norm_pos_iff.mp (ht.trans_le h₁)
  have h₄ := norm_pos_iff.mp (ht.trans_le h₂)
  rw [innerRatio,innerRatio,div_sub_div _ _ h₃ h₄,mul_comm (leftWave Q r) (rightWave R r),norm_div,norm_mul]
  have hden : t^2 ≤ ‖leftWave Q r‖ * ‖leftWave R r‖ := by
    rw [sq]
    exact mul_le_mul h₁ h₂ ht.le (norm_nonneg _)
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (inner_det ht hk hr hi hj he hd) (by positivity) hden

end HawkingRadiation.Response
