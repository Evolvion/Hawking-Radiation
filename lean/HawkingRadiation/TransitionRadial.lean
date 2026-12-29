import HawkingRadiation.TransitionEstimate

/-! # Exact difference of the physical transmission coefficients -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

open Real

variable {E : ℝ}

def decay (r : ℝ) := 1 / (r * √r)

theorem decay_pos (hr : 0 < r) : 0 < decay r := by unfold decay; positivity

theorem decay_integrable (ht : 0 < t) : IntegrableOn decay (Ioi t) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3/2:ℝ) < -1) ht).congr_fun ?_
    measurableSet_Ioi
  intro x hx
  have hp := ht.trans hx
  change x ^ (-3/2:ℝ) = _
  rw [decay,sqrt_eq_rpow,show (-3/2:ℝ) = -(1+1/2) by norm_num,
    rpow_neg hp.le,rpow_add hp,rpow_one]
  simp only [one_div]

theorem inner_continuous (hi : Incoming Q) (ht : 0 < t) :
    ContinuousOn (innerRatio Q) (Ioi t) := by
  intro x hx
  exact ((rightWave_deriv Q ht.le hx).continuousAt.div
    (leftWave_deriv Q ht.le hx).continuousAt
    (norm_pos_iff.mp (ht.trans_le (inner_size hi ht hx).1))).continuousWithinAt

theorem outer_continuous (ho : Outgoing P) (ht : 0 < t) :
    ContinuousOn (outerRatio P) (Ioi t) := by
  intro x hx
  exact ((leftWave_deriv P ht.le hx).continuousAt.div
    (rightWave_deriv P ht.le hx).continuousAt
    (norm_pos_iff.mp (zero_lt_one.trans_le (outer_size ho ht hx)))).continuousWithinAt

theorem kernel_limit {ι : Type*} {l : Filter ι} {p q : ι → ℂ} {a b : ℂ}
    {f : ι → ℝ} (ht : 0 < t) (hk : 0 < k) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hf : Tendsto f l (𝓝 k)) (hp : Tendsto p l (𝓝 a)) (hq : Tendsto q l (𝓝 b)) :
    Tendsto (fun i => kernel (f i) t (p i) (q i)) l (𝓝 (kernel k t a b)) := by
  have hd := denom_ne ha hb
  have hh : 0 < ‖1-a*b‖ := norm_pos_iff.mpr hd
  have he := (hp.mul hq).const_sub 1
  unfold kernel correction transmission
  exact ((hf.const_mul 4).mul ((((hp.norm.pow 2).const_sub 1).mul
    ((hq.norm.pow 2).const_sub 1)).div (((hf.pow 2).const_mul 4 |>.mul_const (t^2)).mul
    (he.norm.pow 2)) (by positivity))).mul
    (Complex.continuous_re.continuousAt.tendsto.comp (((hp.mul hq).div he hd).const_mul Complex.I))

theorem response_continuous (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hk : 0 < k) :
    ContinuousOn (response P Y) (Ioi t) :=
  fun _ hx => kernel_limit ht hk (outer_lt ho ht hx) (inner_lt hi ht hx)
    tendsto_const_nhds (outer_continuous ho ht _ hx) (inner_continuous hi ht _ hx)

theorem response_majorant (hg : Speed g t) (ho : Outgoing P) (hi : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) (hr : t < r) {z : ℝ} (he : 0 ≤ E) (hz : |z| ≤ E / r) :
    |z * response P Y r| ≤ E * budget t k * decay r := by
  have hx := ht.trans hr
  rw [abs_mul]
  refine (mul_le_mul hz (response_bound hg ho hi ht hk hr) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold decay
  ring

theorem response_integrable (hg : Speed g t) (ho : Outgoing P) (hi : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi t)))
    (he : 0 ≤ E) (hz : ∀ r, t < r → |f r| ≤ E / r) :
    IntegrableOn (fun r => f r*response P Y r) (Ioi t) := by
  refine Integrable.mono' ((decay_integrable ht).const_mul (E*budget t k))
    (hf.mul
      ((response_continuous ho hi ht hk).aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact response_majorant hg ho hi ht hk hx he (hz x hx)

theorem endpoints {f f' : ℝ → ℝ} {a b : ℝ} (ha : Tendsto f (𝓝[>] t) (𝓝 a))
    (hb : Tendsto f atTop (𝓝 b)) (hd : ∀ x, t < x → HasDerivAt f (f' x) x)
    (hi : IntegrableOn f' (Ioi t)) : (∫ x in Ioi t, f' x) = b-a := by
  let F := Function.update f t a
  have he : ∀ x, t < x → F x = f x := fun _ hx => Function.update_of_ne hx.ne' _ _
  have hx : F t = a := Function.update_self _ _ _
  have hf : ContinuousWithinAt F (Ici t) t := by
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,hx]
    apply ha.congr'
    filter_upwards [self_mem_nhdsWithin] with x h using (he x h).symm
  rw [← hx]
  refine integral_Ioi_of_hasDerivAt_of_tendsto hf (fun x h => ?_) hi ?_
  · refine (hd x h).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show t < x from h)] with y hy using he y hy
  exact hb.congr' ((eventually_gt_atTop t).mono fun x h => (he x h).symm)

theorem exact_difference {Z : Solution h k (Ioi t)} (hg : Speed g t) (hh : Speed h t)
    (ho : Outgoing P) (hi : Incoming Q) (hz : Outgoing Z) (hj : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) {a b : ℝ} (ha : t < a) (hb : t < b)
    (he : 0 ≤ E) (hd : ∀ x, t < x → |1/h x - 1/g x| ≤ E/x) :
    Z.D Y b - P.D Q a = ∫ x in Ioi t, (1/h x - 1/g x)*response P Y x := by
  have hc : ContinuousOn (fun x => 1/h x-1/g x) (Ioi t) :=
    fun x hx => ((continuousAt_const.div (hh.diff hx).continuousAt (hh.pos hx).ne').sub
      (continuousAt_const.div (hg.diff hx).continuousAt (hg.pos hx).ne')).continuousWithinAt
  exact (endpoints (at_horizon ho hi hj ht hk ha) (at_infinity ho hz hj hg hh ht hk hb)
    (fun _ hx => value_deriv ho hj ht hk hx)
    (response_integrable hg ho hj ht hk (hc.aestronglyMeasurable measurableSet_Ioi) he hd)).symm

end HawkingRadiation.Response
