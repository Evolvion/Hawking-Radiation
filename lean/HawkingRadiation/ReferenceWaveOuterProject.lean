import HawkingRadiation.ReferenceWaveOuterAB

/-! # Closed form of the fixed-radius field variation

The integral supplied by the Schwarzschild projection can be integrated
once in the dimensionless radius. This identifies the actual density
that occurs in the wall expansion.
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

variable {k x r z : ℝ}

def vel (z : ℝ) := (cos z - sinc z)/z

theorem velocity1_eq (hk : 0 < k) (hx : 0 < x) : velocity1 k x = vel (k*x) := by
  let f (z : ℝ) := (k*z*cos (k*z) - sin (k*z))/k^2
  have hd (z : ℝ) (hz : z ∈ Ioo (0:ℝ) x) :
      HasDerivAt f (-(k*z^2*sinc (k*z))) z := by
    have hu := (hasDerivAt_id' z).const_mul k
    apply (((hu.fun_mul hu.cos).fun_sub hu.sin).div_const _).congr_deriv
    have hp := hz.1
    rw [sinc_of_ne_zero (mul_pos hk hp).ne']
    field_simp
    ring
  have hc : Continuous (fun z : ℝ => -(k*z^2*sinc (k*z))) := by fun_prop
  rw [velocity1,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    (by unfold f; fun_prop) hd (hc.intervalIntegrable _ _),vel,sinc_of_ne_zero (mul_pos hk hx).ne']
  simp only [f,mul_zero,sin_zero,zero_mul,sub_zero,zero_div]
  field_simp

theorem dSinc (hz : 0 < z) : HasDerivAt sinc (vel z) z := by
  have hh := (hasDerivAt_sin z).fun_div (hasDerivAt_id' z) hz.ne'
  apply (hh.congr_of_eventuallyEq (f₁ := sinc) ?_).congr_deriv
  · rw [vel,sinc_of_ne_zero hz.ne']
    field_simp
  filter_upwards [eventually_gt_nhds hz] with y hy using sinc_of_ne_zero hy.ne'

theorem dVel (hz : 0 < z) : HasDerivAt vel (-2*vel z/z-sinc z) z := by
  apply (((hasDerivAt_cos z).fun_sub (dSinc hz)).fun_div (hasDerivAt_id' z) hz.ne').congr_deriv
  unfold vel
  rw [sinc_of_ne_zero hz.ne']
  field_simp
  ring

theorem vel_bound (hz : 0 < z) : |vel z| ≤ 2*z := by
  rw [vel,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  have hc := Throat.cos_bound z
  have hh := abs_le.mp (sinc_local hz).1
  rw [abs_le]
  constructor <;> linarith only [hc,hh.1,hh.2,cos_le_one z,sq_nonneg z]

theorem vel_cont : ContinuousOn vel (Ici 0) := by
  intro z hz
  rcases (show 0 ≤ z from hz).eq_or_lt with rfl|hp
  · rw [ContinuousWithinAt,show vel 0 = 0 by simp [vel]]
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hh : Tendsto (fun z => 2*z) (𝓝[≥] (0:ℝ)) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[≥] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul (2:ℝ)
    apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl|hx
    · simp [vel]
    exact vel_bound hx
  exact (dVel hp).continuousAt.continuousWithinAt

def turn (w z : ℝ) :=
  (sinc z*cos (w-z)-cos w-vel z*sin (w-z))/2 -
    2*(sin w*A z-cos w*B z)

theorem dTurn (w : ℝ) (hz : 0 < z) :
    HasDerivAt (turn w) (vel z*cos (w-z)+(vel z/z-sinc z)*sin (w-z)) z := by
  have hh := (hasDerivAt_id' z).const_sub w
  apply ((((((dSinc hz).fun_mul hh.cos).sub_const (cos w)).fun_sub
    ((dVel hz).fun_mul hh.sin)).div_const 2).fun_sub
    ((((dA hz).const_mul (sin w)).fun_sub ((dB hz).const_mul (cos w))).const_mul 2)).congr_deriv
  rw [sin_sub,sinc_of_ne_zero hz.ne']
  field_simp
  ring

private def kernel (k r x : ℝ) :=
  k*(vel (k*x)*cos (k*r-k*x)+(vel (k*x)/(k*x)-sinc (k*x))*sin (k*r-k*x))

private theorem kernel_bound (hk : 0 < k) (hm : 0 < r) :
    IntervalIntegrable (kernel k r) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le]
  have hc : ContinuousOn (kernel k r) (Ioc 0 r) := by
    intro x hx
    have hu := mul_pos hk hx.1
    have hv := (dVel hu).continuousAt
    have hf : ContinuousAt (fun z => vel (k*z)) x :=
      hv.comp (continuousAt_const.mul continuousAt_id)
    apply ContinuousAt.continuousWithinAt
    unfold kernel
    fun_prop (disch := exact hu.ne')
  apply Integrable.mono' (integrableOn_const (C := k*(2*(k*r)+3))
    (by rw [Real.volume_Ioc]; finiteness)) (hc.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp := mul_pos hk hx.1
  unfold kernel
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hk]
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul _ (sin _)]
  apply add_le_add
  · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((vel_bound hp).trans (by linarith only [mul_le_mul_of_nonneg_left hx.2 hk.le]))
  apply (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
  apply (abs_sub ..).trans
  rw [abs_div,abs_of_pos hp]
  exact (add_le_add ((div_le_iff₀ hp).mpr (vel_bound hp)) (abs_sinc_le_one _)).trans_eq (by norm_num)

theorem field1_eq (m : ℝ) (hk : 0 < k) (hr : 0 < r) :
    field1 m k r = m*turn (k*r) (k*r)/r := by
  let f x := turn (k*r) (k*x)
  have hc : ContinuousOn f (Icc 0 r) := by
    have hg : ContinuousOn (turn (k*r)) (Ici 0) := by
      have ha := A_cont
      have hb := B_cont
      have hv := vel_cont
      unfold turn
      fun_prop
    exact hg.comp (continuousOn_const.mul continuousOn_id) (fun _ hx => mul_nonneg hk.le hx.1)
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) r) : HasDerivAt f (kernel k r x) x := by
    apply ((dTurn (k*r) (mul_pos hk hx.1)).comp x ((hasDerivAt_id' x).const_mul k)).congr_deriv
    unfold kernel
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc hd (kernel_bound hk hr)
  have hf : f 0 = 0 := by simp [f,turn,A_zero,B_zero,vel]
  rw [hf,sub_zero] at he
  rw [field1,← show (∫ x in (0:ℝ)..r, kernel k r x) = turn (k*r) (k*r) from he]
  congr 2
  rw [intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_of_le hr.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only [rotated,kernel]
  have hp := hx.1
  rw [velocity1_eq hk hp,mul_sub]
  field_simp

def U (z : ℝ) := sin z^2*A z-sin z*cos z*B z
def V (z : ℝ) := sin (2*z)*A z-cos (2*z)*B z
def C (z : ℝ) := cos (2*z)*A z+sin (2*z)*B z
def F (z : ℝ) := sin z^2/z^5 + 3*sin z*cos z/z^4 - 4/z^3 + 12*U z/z^4

theorem density1_eq (m : ℝ) (hk : 0 < k) (hx : 0 < x) :
    density1 m k x = m*k^3*F (k*x) := by
  rw [density1,field1_eq m hk hx]
  simp only [turn,F,U,sub_self,sin_zero,cos_zero,mul_zero,mul_one,sub_zero,
    sinc_of_ne_zero (mul_pos hk hx).ne']
  field_simp
  ring

theorem density1_cont (m : ℝ) (hk : 0 < k) : ContinuousOn (density1 m k) (Ioi 0) := by
  have ha : ContinuousOn (fun x => A (k*x)) (Ioi 0) :=
    A_cont.comp (continuousOn_const.mul continuousOn_id) (fun _ hx => (mul_pos hk hx).le)
  have hb : ContinuousOn (fun x => B (k*x)) (Ioi 0) :=
    B_cont.comp (continuousOn_const.mul continuousOn_id) (fun _ hx => (mul_pos hk hx).le)
  have hc : ContinuousOn (fun x => m*k^3*F (k*x)) (Ioi 0) := by
    unfold F U
    fun_prop (disch := intro x hx; have hp := mul_pos hk (show 0 < x from hx); positivity)
  exact hc.congr (fun _ hx => density1_eq m hk hx)

end HawkingRadiation.ReferenceWave.Outer
