import HawkingRadiation.TraceGeometryReserve

/-! # Rigidity of the integrated speed bound

At equality the lapse and charge function are constant. The horizon
and the lapse normalization then fix the entire RN exterior. Conversely,
the RN speed integrates to the bound by an elementary primitive.
-/

noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

private lemma trace_constant {u : ℝ → ℝ} (hc : ContinuousOn u (Ici 1))
    (hd : ∀ x : ℝ, 1 < x → HasDerivAt u 0 x) {r : ℝ} (hr : 1 ≤ r) : u r = u 1 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0)
    hr (hc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

private lemma trace_fields (e : Exterior) (h : ∀ r > 1, e.U r = 0 ∧ e.V r = 0) :
    ∀ r ≥ 1, e.A r = 1 ∧ e.f r = (1-1/r)*(1-(1-e.τ)/r) := by
  have hA (r : ℝ) (hr : 1 ≤ r) : e.A r = e.A 1 := by
    refine trace_constant e.cA ?_ hr
    intro x hx
    refine (e.dA hx).congr_deriv ?_
    change e.A x * e.U x / x = 0
    rw [(h x hx).1, mul_zero, zero_div]
  have hA₁ : e.A 1 = 1 := by
    have ht : Tendsto e.A atTop (𝓝 (e.A 1)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx using (hA x hx).symm
    exact tendsto_nhds_unique ht e.normalized
  have hW (r : ℝ) (hr : 1 ≤ r) : e.W r = 1-e.τ := by
    have hc : ContinuousOn e.W (Ici 1) :=
      (continuousOn_id.pow 2).mul (continuousOn_const.mul e.cP)
    have hd (x : ℝ) (hx : 1 < x) : HasDerivAt e.W 0 x := by
      refine (e.dW hx).congr_deriv ?_
      rw [(h x hx).1, (h x hx).2]
      ring
    rw [trace_constant hc hd hr, Exterior.W, Exterior.Q, Exterior.τ, hA₁]
    ring
  have hcM : ContinuousOn (fun x => e.M x + (1-e.τ)/x) (Ici 1) :=
    (continuousOn_id.mul (continuousOn_const.sub e.cf)).add
      (continuousOn_const.div continuousOn_id
        (fun _ hx => (zero_lt_one.trans_le (mem_Ici.mp hx)).ne'))
  have hdM (x : ℝ) (hx : 1 < x) :
      HasDerivAt (fun x => e.M x + (1-e.τ)/x) 0 x := by
    have hx₀ := zero_lt_one.trans hx
    have he := e.fU hx
    rw [(h x hx).1, mul_zero] at he
    have hE : 2*e.E x = (1-e.τ)/x^2 := by
      rw [← hW x hx.le, Exterior.W, Exterior.Q, mul_div_cancel_left₀ _
        (sq_pos_of_pos hx₀).ne']
      linarith
    refine ((e.dM hx).fun_add
      ((hasDerivAt_const _ _).fun_div (hasDerivAt_id' x) hx₀.ne')).congr_deriv ?_
    rw [hE]
    ring
  intro r hr
  refine ⟨(hA r hr).trans hA₁, ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have hm := trace_constant hcM hdM hr
  simp only [Exterior.M, e.horizon, sub_zero, one_mul, div_one] at hm
  field_simp at hm ⊢
  linarith

private lemma trace_integral_RN (e : Exterior)
    (hs : ∀ r > 1, e.g r = (1-1/r)*(1-(1-e.τ)/r)) :
    (∫ r in Ioi 1, e.g r / r^2) = (2+e.τ)/6 := by
  let F (x : ℝ) := -(1/x) + (2-e.τ)/2*(1/x)^2 - (1-e.τ)/3*(1/x)^3
  have hd (x : ℝ) (hx : 1 < x) : HasDerivAt F (e.g x/x^2) x := by
    have hx₀ := zero_lt_one.trans hx
    have hi := (hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id' x) hx₀.ne'
    refine ((hi.neg.fun_add ((hi.fun_pow 2).const_mul ((2-e.τ)/2))).fun_sub
      ((hi.fun_pow 3).const_mul ((1-e.τ)/3))).congr_deriv ?_
    rw [hs x hx]
    norm_num
    field_simp
    ring
  have hc : ContinuousWithinAt F (Ici 1) 1 := by
    unfold F
    fun_prop (disch := norm_num)
  have ht : Tendsto F atTop (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa [F] using (hi.neg.add ((hi.pow 2).const_mul ((2-e.τ)/2))).sub
      ((hi.pow 3).const_mul ((1-e.τ)/3))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (g' := fun x => e.g x / x^2) hc hd
    (fun _ hx => div_nonneg (e.speed_bounds hx).1.le (sq_nonneg _)) ht]
  unfold F
  ring

/-- Equality fixes both metric coefficients, including their horizon values. -/
theorem integrated_speed_eq_fields (e : Exterior) :
    (∫ r in Ioi 1, e.g r / r^2) = (2+e.τ)/6 ↔
      ∀ r ≥ 1, e.A r = 1 ∧ e.f r = (1-1/r)*(1-(1-e.τ)/r) := by
  refine ⟨fun h => trace_fields e (fun _ hr => integrated_speed_saturation e h hr), ?_⟩
  intro h
  apply trace_integral_RN e
  intro r hr
  rw [Exterior.g, (h r hr.le).1, one_mul, (h r hr.le).2]

/-- Equivalently, equality holds precisely for the RN speed. -/
theorem integrated_speed_eq (e : Exterior) :
    (∫ r in Ioi 1, e.g r / r^2) = (2+e.τ)/6 ↔
      ∀ r > 1, e.g r = (1-1/r)*(1-(1-e.τ)/r) := by
  refine ⟨?_, trace_integral_RN e⟩
  intro h r hr
  obtain ⟨ha,hf⟩ := (integrated_speed_eq_fields e).mp h r hr.le
  rw [Exterior.g, ha, one_mul, hf]

end HawkingRadiation.Uniform
