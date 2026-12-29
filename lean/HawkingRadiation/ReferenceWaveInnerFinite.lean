import HawkingRadiation.ReferenceWaveCore

/-! # Finite part of the charged integral with moving frequency shift -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

variable {e : ℕ → Exterior} {t δ μ D N : ℕ → ℝ} {k α A b r s : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, AtCut (e n) (t n) k (D n) (N n)}

theorem weight_cont (hs : 0 < s) : ContinuousAt W s := by
  have hp := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  unfold W
  fun_prop (disch := positivity)

namespace Track
variable (h : Track w δ μ α A b g)
include h

theorem drift_limit :
    Tendsto (fun n => drift ((e n).A 1) (shift (e n) (t n) (δ n)) k) atTop
      (𝓝 (drift A b k)) := by
  have ha := h.lapse_pos
  exact (((tendsto_const_nhds.div (h.lapse.pow 2) (by positivity)).add
    ((tendsto_const_nhds.div h.lapse ha.ne').mul h.offset)).const_mul 2).mul_const _

theorem integral_limit :
    Tendsto (fun n => ((∫ s in Ioi (start (δ n)), (w n).dissipation (δ n) s) -
      loss k/(e n).A 1 - drift ((e n).A 1) (shift (e n) (t n) (δ n)) k*t n*log (1/t n))
        /t n) atTop (𝓝 (integralPart A b k)) := by
  have hk := h.positive
  have ha := h.floor
  have hl := ge_of_tendsto h.startAt (.of_forall fun n => show 1/2 ≤ start (δ n)/t n from
    (le_div_iff₀ (h.time n)).mpr (by linarith [(h.profile n).start_mem.1]))
  have h₁ : 0 ≤ c₁ α k := by unfold c₁ slow phaseC coreC middleC; positivity
  have h₂ : 0 ≤ c₂ α k := by unfold c₂ fast phaseC coreC middleC; positivity
  simp_rw [← leading_integral]
  refine regular_limit (v := fun n => leading ((e n).A 1) k) (J := 20*k^2/α)
    (K := 2*c₂ α k) (M := c₁ α k) (L := farC α k)
    h.cold h.startAt h.drift_limit hl h₁ (by positivity) (by positivity) ?_
    (fun _ hx => h.leading_start hx) (fun _ hx => h.fixed_density hx) (fun _ hy => h.start_density hy)
  filter_upwards [h.late,h.vanishing_start.eventually_lt_const zero_lt_one] with n hn hv
  have hp := h.time n
  have hA := (e n).A_pos (r := 1) le_rfl
  refine ⟨hp,(h.profile n).start_mem.1,hv.le,?_,((w n).identity (h.profile n)).1,?_,
    leading_integrable hk hA,?_,?_,?_⟩
  · intro x hx
    have hu := (h.profile n).start_pos.trans_le hx.1
    have hr := ((h.profile n).drad hx.1).continuousAt
    have hb := ((w n).coreB (h.profile n) hx.1).continuousAt
    exact ((((continuousAt_const.mul (hr.pow 3)).mul (hb.pow 2)).mul
      (weight_cont hu)).div_const _).continuousWithinAt
  · intro x hx
    have hu : ContinuousAt (fun x => sin (k*x)) x := by fun_prop
    exact (((continuousAt_const.mul (hu.pow 2)).mul (weight_cont hx)).div_const _).continuousWithinAt
  · intro x hx
    exact (leading_bound hk hA hx).trans
      (div_le_div_of_nonneg_left (by positivity) ha (h.profile n).floor)
  · intro x hx
    have hu := near (w n) (h.profile n) hk hn hx.1.le hx.2
    have hx' := (h.profile n).start_pos.trans hx.1
    have hz : t n/x ≤ 2 := (div_le_iff₀ hx').mpr (by linarith [(h.profile n).start_mem.1,hx.1])
    have he : t n/x ≤ 2*√(t n/x) := by
      have hh := sq_sqrt (by positivity : 0 ≤ t n/x)
      nlinarith only [hz,hh,sqrt_nonneg (t n/x)]
    apply hu.trans
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ c₂ α k*(t n/x) by positivity)]
  exact fun _ hx => far (w n) (h.profile n) hk hn (hv.trans hx).le hx.le

end Track
end HawkingRadiation.ReferenceWave.Inner
