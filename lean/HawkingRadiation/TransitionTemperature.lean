import HawkingRadiation.TransitionOptimality

/-! # Uniform bounds on compact positive temperature intervals -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

open Transfer HawkingRadiation.Uniform

variable {k t u : ℝ}

theorem budget_mono (ht : 0 < t) (hk : 0 < k) (hu : t ≤ u) :
    budget u k ≤ budget t k := by
  have hp := ht.trans_le hu
  unfold budget
  gcongr

theorem weighted_mono (ht : 0 < t) (hk : 0 < k) (hu : t ≤ u) :
    ‖budget u k * weight k‖ ≤ budget t k * weight k := by
  rw [Real.norm_of_nonneg (mul_pos (budget_pos (ht.trans_le hu) hk) (weight_pos hk)).le]
  exact mul_le_mul_of_nonneg_right (budget_mono ht hk hu) (weight_pos hk).le

theorem thermalBudget_cont (ht : 0 < t) : ContinuousAt thermalBudget t := by
  have hp := half_pos ht
  have he : ∀ᶠ u in 𝓝 t, t/2 < u := lt_mem_nhds (half_lt_self ht)
  refine continuousAt_of_dominated (F := fun u k => budget u k * weight k)
    ?_ ?_ (weighted_integrable hp) ?_
  · filter_upwards [he] with u hu using (weighted_integrable (hp.trans hu)).aestronglyMeasurable
  · filter_upwards [he] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using weighted_mono hp hk hu.le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hh : 0 < k := hk
  unfold budget
  fun_prop (disch := positivity)

theorem controlConstant_cont (ha : 1 < a) (hτ : τ ∈ Ioc (0:ℝ) 1) (b : ℝ) :
    ContinuousAt (controlConstant a b) τ := by
  have hh : ContinuousAt (annulusFloor a) τ := by unfold annulusFloor; fun_prop
  exact continuousAt_const.div (hh.pow 2) (sq_pos_of_pos (annulusFloor_pos ha hτ)).ne'

theorem kernel_scale_limit {ι : Type*} {l : Filter ι} {p q : ι → ℂ} {u : ι → ℝ}
    {x y : ℂ} (ht : 0 < t) (hk : 0 < k) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hu : Tendsto u l (𝓝 t)) (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 y)) :
    Tendsto (fun i => kernel k (u i) (p i) (q i)) l (𝓝 (kernel k t x y)) := by
  have hd := denom_ne hx hy
  have hh := norm_pos_iff.mpr hd
  have he := (hp.mul hq).const_sub 1
  unfold kernel correction transmission
  exact (Tendsto.const_mul (4*k) ((((hp.norm.pow 2).const_sub 1).mul
    ((hq.norm.pow 2).const_sub 1)).div (((hu.pow 2).const_mul (4*k^2)).mul
    (he.norm.pow 2)) (by positivity))).mul
    (Complex.continuous_re.continuousAt.tendsto.comp (((hp.mul hq).div he hd).const_mul Complex.I))

theorem thermal_weight_bound {g : ℝ → ℝ} (M : Modes g u)
    (ht : 0 < t) (hk : 0 < k) (hu : t ≤ u) (hr : 1 < r) :
    ‖M.atCut M k (u*r)*weight k‖ ≤ budget t k*weight k/√t := by
  have hp := ht.trans_le hu
  refine (M.weighted_bound M hk (lt_mul_of_one_lt_right hp hr)).trans ?_
  have h := weight_pos hk
  have h' := budget_pos ht hk
  have h'' := budget_pos hp hk
  gcongr
  exact budget_mono ht hk hu

theorem Direction.optical_temp (d : Direction) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hr : 1 < r) (s : ℝ) :
    ContinuousAt (fun u => d.optical u r s) τ := by
  have hh : ContinuousAt (fun u => d.jump u r s) τ := by
    cases d
    · simp only [jump,hu,Layer.RN]
      by_cases h : r < s
      · simp only [ite_eq_left h]; exact continuousAt_const
      simp only [ite_eq_right h]
      fun_prop
    · exact continuousAt_const
  have h : ContinuousAt (fun u => Layer.RN u r) τ := by unfold Layer.RN; fun_prop
  exact hh.neg.div (h.pow 2) (sq_pos_of_pos (rn_speed_bounds hτ hr).1).ne'

end HawkingRadiation.Response
