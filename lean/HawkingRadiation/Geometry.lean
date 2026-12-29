import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static spherical exteriors in horizon units

The inputs are the three radial equations (10), the dominant energy
condition and the boundary data. Only first derivatives in the open
exterior and continuity of the metric and pressure at the horizon
are used. In particular no derivative sign for the speed is assumed.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace HawkingRadiation

/-- Monotonicity up to the left endpoint does not require differentiability there. -/
theorem monotone_from_horizon {u : ℝ → ℝ} (hc : ContinuousOn u (Ici 1))
    (hd : ∀ r : ℝ, 1 < r → ∃ d : ℝ, HasDerivAt u d r ∧ 0 ≤ d) :
    MonotoneOn u (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hc
  · rw [interior_Ici]
    exact fun r hr => (hd r hr).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro r hr
    obtain ⟨d, h, hpos⟩ := hd r hr
    exact h.deriv.symm ▸ hpos

/-- The fields E, P, S include the factor 4πr². The derivative variable is r. -/
structure Exterior where
  f : ℝ → ℝ
  A : ℝ → ℝ
  E : ℝ → ℝ
  P : ℝ → ℝ
  S : ℝ → ℝ
  cf : ContinuousOn f (Ici 1)
  cA : ContinuousOn A (Ici 1)
  cP : ContinuousOn P (Ici 1)
  horizon : f 1 = 0
  regular : P 1 = -E 1
  nondegenerate : 0 < 1 + 2 * P 1
  f_pos : ∀ {r}, 1 < r → 0 < f r
  A_pos : ∀ {r}, 1 ≤ r → 0 < A r
  normalized : Tendsto A atTop (𝓝 1)
  radial : ∀ {r}, 1 ≤ r → |P r| ≤ E r
  tangential : ∀ {r}, 1 ≤ r → |S r| ≤ E r
  df : ∀ {r}, 1 < r → HasDerivAt f ((1 - f r - 2 * E r) / r) r
  dA : ∀ {r}, 1 < r → HasDerivAt A (A r * ((E r + P r) / f r) / r) r
  dP : ∀ {r}, 1 < r → HasDerivAt P
    ((2 * S r - ((E r + P r) / f r) * (1 - f r + 2 * P r) / 2) / r) r

namespace Exterior

variable (e : Exterior) {r : ℝ}

/-- Temperature 4π r_h T_H. -/
def τ : ℝ := e.A 1 * (1 + 2 * e.P 1)
def g (r : ℝ) : ℝ := e.A r * e.f r
def M (r : ℝ) : ℝ := r * (1 - e.f r)
def Mg (r : ℝ) : ℝ := r * (1 - e.g r)
def Q (r : ℝ) : ℝ := -2 * e.P r
def U (r : ℝ) : ℝ := (e.E r + e.P r) / e.f r
def V (r : ℝ) : ℝ := 2 * (e.E r - e.S r)
def W (r : ℝ) : ℝ := r ^ 2 * e.Q r

theorem E_nonneg (hr : 1 ≤ r) : 0 ≤ e.E r := (abs_nonneg _).trans (e.radial hr)

theorem U_nonneg (hr : 1 < r) : 0 ≤ e.U r :=
  div_nonneg (by linarith [(abs_le.mp (e.radial hr.le)).1]) (e.f_pos hr).le

theorem V_nonneg (hr : 1 ≤ r) : 0 ≤ e.V r :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (abs_le.mp (e.tangential hr)).2)

theorem Q_le (hr : 1 ≤ r) : e.Q r ≤ 2 * e.E r := by
  unfold Q
  linarith [(abs_le.mp (e.radial hr)).1]

theorem fU (hr : 1 < r) : e.f r * e.U r = e.E r + e.P r := by
  unfold U
  exact mul_div_cancel₀ _ (e.f_pos hr).ne'

theorem lapse_mono : MonotoneOn e.A (Ici 1) := by
  apply monotone_from_horizon e.cA
  intro r hr
  refine ⟨_, e.dA hr, ?_⟩
  exact div_nonneg (mul_nonneg (e.A_pos hr.le).le (e.U_nonneg hr)) (by linarith)

theorem lapse_le_one (hr : 1 ≤ r) : e.A r ≤ 1 := by
  apply ge_of_tendsto e.normalized
  filter_upwards [eventually_ge_atTop r] with x hx
  exact e.lapse_mono hr (hr.trans hx) hx

theorem temperature : e.τ ∈ Ioc (0 : ℝ) 1 := by
  have ha := e.A_pos (r := 1) le_rfl
  have hp := e.nondegenerate
  refine ⟨mul_pos ha hp, ?_⟩
  unfold τ
  have h := e.lapse_le_one (r := 1) le_rfl
  have hP : e.P 1 ≤ 0 := by rw [e.regular]; exact neg_nonpos.mpr (e.E_nonneg le_rfl)
  nlinarith

theorem dM (hr : 1 < r) : HasDerivAt e.M (2 * e.E r) r := by
  have hr0 : 0 < r := by linarith
  convert (hasDerivAt_id' r).fun_mul ((e.df hr).const_sub 1) using 1
  · rfl
  field_simp
  ring

theorem mass_mono : MonotoneOn e.M (Ici 1) := by
  refine monotone_from_horizon (continuousOn_id.mul (continuousOn_const.sub e.cf)) ?_
  exact fun _ hr => ⟨_, e.dM hr, mul_nonneg (by norm_num) (e.E_nonneg hr.le)⟩

theorem mass_ge_one (hr : 1 ≤ r) : 1 ≤ e.M r := by
  have h : e.M 1 = 1 := by simp [M, e.horizon]
  exact h ▸ e.mass_mono (mem_Ici.mpr le_rfl) hr hr

theorem f_nonneg (hr : 1 ≤ r) : 0 ≤ e.f r := by
  rcases hr.eq_or_lt with h | h
  · rw [← h, e.horizon]
  exact (e.f_pos h).le

theorem f_upper (hr : 1 ≤ r) : e.f r ≤ 1 - 1 / r := by
  have h := e.mass_ge_one hr
  unfold M at h
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < r)]
  linarith

theorem f_lt_one (hr : 1 ≤ r) : e.f r < 1 :=
  (e.f_upper hr).trans_lt (sub_lt_self _ (one_div_pos.mpr (by linarith)))

theorem speed_bounds (hr : 1 < r) : 0 < e.g r ∧ e.g r ≤ e.f r ∧ e.f r ≤ 1 - 1 / r :=
  ⟨mul_pos (e.A_pos hr.le) (e.f_pos hr),
    mul_le_of_le_one_left (e.f_pos hr).le (e.lapse_le_one hr.le), e.f_upper hr.le⟩

theorem M_le_Mg (hr : 1 ≤ r) : e.M r ≤ e.Mg r := by
  have hg : e.g r ≤ e.f r :=
    mul_le_of_le_one_left (e.f_nonneg hr) (e.lapse_le_one hr)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hg 1) (by linarith)

theorem dg (hr : 1 < r) :
    HasDerivAt e.g (e.A r * (1 - e.f r - e.E r + e.P r) / r) r := by
  have hf := e.f_pos hr
  have hr0 : 0 < r := by linarith
  convert (e.dA hr).fun_mul (e.df hr) using 1
  · rfl
  field_simp
  ring

theorem dMg (hr : 1 < r) :
    HasDerivAt e.Mg (1 - e.A r + e.A r * (e.E r - e.P r)) r := by
  have hr0 : 0 < r := by linarith
  convert (hasDerivAt_id' r).fun_mul ((e.dg hr).const_sub 1) using 1
  · rfl
  unfold g
  field_simp
  ring

theorem optical_mass_mono : MonotoneOn e.Mg (Ici 1) := by
  refine monotone_from_horizon
    (continuousOn_id.mul (continuousOn_const.sub (e.cA.mul e.cf))) ?_
  intro r hr
  exact ⟨_, e.dMg hr, add_nonneg (sub_nonneg.mpr (e.lapse_le_one hr.le))
    (mul_nonneg (e.A_pos hr.le).le (sub_nonneg.mpr (abs_le.mp (e.radial hr.le)).2))⟩

theorem dW (hr : 1 < r) : HasDerivAt e.W
    (r * ((1 - 5 * e.f r - e.Q r) * e.U r + 2 * e.V r)) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  convert ((hasDerivAt_id' r).fun_pow 2).fun_mul ((e.dP hr).const_mul (-2)) using 1
  · rfl
  unfold Q U V
  field_simp
  ring

/-- Integrated horizon barrier. The r² integrating factor avoids any sign
assumption on 1 − Q away from the horizon. -/
theorem pressure_estimate (hr : 1 ≤ r) :
    e.A r * (1 - e.Q r) ≤ e.τ + 7 * (r - 1) := by
  let B (s : ℝ) := s ^ 2 - 1 + 5 * s * (s - 1) * e.A s -
      s ^ 2 * e.A s * (1 + 2 * e.P s)
  have hc : ContinuousOn B (Ici 1) := by
    have hcA := e.cA
    have hcP := e.cP
    unfold B
    fun_prop
  have hm : MonotoneOn B (Ici 1) := by
    apply monotone_from_horizon hc
    intro s hs
    have hs0 : 0 < s := by linarith
    have hf := e.f_pos hs
    have hA := e.A_pos hs.le
    have hid := hasDerivAt_id' s
    have hD := (((hid.fun_pow 2).sub_const 1).add
      (((hid.const_mul 5).fun_mul (hid.sub_const 1)).fun_mul (e.dA hs))).sub
      (((hid.fun_pow 2).fun_mul (e.dA hs)).fun_mul (((e.dP hs).const_mul 2).const_add 1))
    let d := 2 * s * (1 - e.A s) + 5 * (2 * s - 1) * e.A s +
        5 * (e.M s - 1) * e.A s * e.U s + 2 * s * e.A s * e.V s
    refine ⟨d, ?_, ?_⟩
    · convert hD using 1
      unfold d M U V
      field_simp
      ring
    · have h₁ := sub_nonneg.mpr (e.lapse_le_one hs.le)
      have h₂ : 0 < 2 * s - 1 := by linarith
      have h₃ := sub_nonneg.mpr (e.mass_ge_one hs.le)
      have h₄ := e.U_nonneg hs
      have h₅ := e.V_nonneg hs.le
      unfold d
      positivity
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
  have h₁ : 0 ≤ r * (r - 1) := mul_nonneg (by linarith) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (e.lapse_le_one hr) h₁
  have h₃ : 0 ≤ r ^ 2 - 1 := by nlinarith
  have h₄ := mul_nonneg h₃ e.temperature.1.le
  have h₆ : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
  have h₇ : 0 ≤ r * (r - 1) ^ 2 := mul_nonneg (by linarith) h₆
  apply le_of_mul_le_mul_left _ (show 0 < r ^ 2 by nlinarith)
  dsimp [B] at h
  unfold τ Q at *
  linarith only [h, h₂, h₄, h₆, h₇]

end Exterior
end HawkingRadiation
