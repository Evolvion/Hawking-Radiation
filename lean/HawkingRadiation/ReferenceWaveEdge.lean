import HawkingRadiation.ReferenceWaveOuterFinite

/-! # Static response of the finite matter interval

At second order the field in the intervening region only enters via
the square of its first variation. This variation is the harmonic
travel time from a fixed sphere to infinity.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer

theorem travel_limit {r : ℝ} (hr : 2 ≤ r) :
    Tendsto (fun τ => lead (reference τ).g r) (𝓝[>] (0:ℝ)) (𝓝 (lead limitSpeed r)) := by
  have hp := AStar_pos
  have hr' : 0 < r := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr').const_mul
    (1/(AStar/2/25))
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [reference_eventually] with τ hτ
    obtain ⟨_,_,h⟩ := hτ
    exact (h.travel_bound hr).1.aestronglyMeasurable
  · filter_upwards [reference_eventually] with τ hτ
    obtain ⟨_,_,h⟩ := hτ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu := h.middle_floor (hr.trans (le_of_lt hx))
    have hg : 0 < (reference τ).g x := lt_of_lt_of_le (by positivity) hu
    have hx' := hr'.trans hx
    rw [travel,Real.norm_of_nonneg (by positivity),rpow_neg hx'.le,rpow_two,
      ← div_eq_mul_inv,div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := hr'.trans hx
  have hu := speed_limit (hr.trans (le_of_lt hx))
  have hg : 0 < limitSpeed x := by
    refine lt_of_lt_of_le (by positivity : 0 < AStar/2/25) (ge_of_tendsto hu ?_)
    filter_upwards [reference_eventually] with τ hτ
    obtain ⟨_,_,h⟩ := hτ
    exact h.middle_floor (hr.trans (le_of_lt hx))
  exact tendsto_const_nhds.div (hu.mul_const (x^2)) (by positivity)

namespace Inner

structure Track {e : ℕ → Exterior} {t D N : ℕ → ℝ} {k : ℝ}
    (w : ∀ n, AtCut (e n) (t n) k (D n) (N n)) (δ μ : ℕ → ℝ)
    (α A b : ℝ) (g : ℝ → ℝ) : Prop where
  profile : ∀ n, Profile (e n) (t n) α (δ n) (μ n)
  positive : 0 < k
  cold : Tendsto t atTop (𝓝 0)
  lapse : Tendsto (fun n => (e n).A 1) atTop (𝓝 A)
  offset : Tendsto (fun n => shift (e n) (t n) (δ n)) atTop (𝓝 b)
  startAt : Tendsto (fun n => start (δ n)/t n) atTop (𝓝 (1/A))
  speed : ∀ r, 2 ≤ r → Tendsto (fun n => (e n).g r) atTop (𝓝 (g r))
  tail : Tendsto (fun n => lead (e n).g 12) atTop (𝓝 (lead g 12))

def middle (g : ℝ → ℝ) (r : ℝ) :=
  lead g 12 + ∫ x in r..12, travel g x

def edgePart (g : ℝ → ℝ) (k : ℝ) :=
  (∫ x in (2:ℝ)..12, 4*x^3*(k*middle g x)^2) - (144*k*lead g 12)^2

variable {e : ℕ → Exterior} {t δ μ D N : ℕ → ℝ} {k α A b r : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, AtCut (e n) (t n) k (D n) (N n)}

namespace Track
variable (h : Track w δ μ α A b g)
include h

theorem floor : 0 < α := (h.profile 0).positive

theorem time (n : ℕ) : 0 < t n := (h.profile n).time

theorem lapse_pos : 0 < A :=
  h.floor.trans_le (ge_of_tendsto h.lapse (.of_forall fun n => (h.profile n).floor))

theorem late : ∀ᶠ n in atTop, k*t n ≤ 1/144 := by
  have hh := h.cold.const_mul k
  rw [mul_zero] at hh
  exact (hh.eventually_lt_const (by norm_num : (0:ℝ)<1/144)).mono fun _ hn => hn.le

theorem edge_slope (hr : r ∈ Icc (2:ℝ) 12) :
    Tendsto (fun n => ((w n).A r-1)/t n) atTop (𝓝 0) := by
  let c := k*12^2*(middleC α*k)/(α/25)
  have hk := h.positive
  have ha := h.floor
  have hc : 0 ≤ c := by unfold c middleC; positivity
  have hh := h.cold.const_mul (c*(12-r))
  rw [mul_zero] at hh
  refine vanish hh ?_
  filter_upwards [h.late] with n hn
  have ht := h.time n
  have hu := varying (F := (w n).A) (C := c*t n^2) hr.2 fun x hx => by
    have he := hr.1.trans hx.1
    have hp : 1 < x := by linarith
    have hx' := zero_lt_one.trans hp
    have hg := ((e n).speed_bounds hp).1
    have hv := ((w n).middle_values (h.profile n) hk hn (r := x) ⟨he,hx.2⟩).2
    refine ⟨_,(w n).dA (h.profile n) hp,?_⟩
    rw [abs_div,abs_of_pos hg,abs_mul,abs_of_pos (by positivity : 0 < k*t n*x^2)]
    have hm : 0 ≤ middleC α := by unfold middleC; positivity
    refine (div_le_div₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hx.2 2) (mul_pos hk ht).le)
      hv (abs_nonneg _) (by positivity)) (by positivity) ((h.profile n).middle_floor he)).trans_eq ?_
    unfold c
    ring
  rw [((w n).start_values (h.profile n)).1,abs_sub_comm] at hu
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact hu.trans_eq (by ring)

theorem edge_first (hr : r ∈ Icc (2:ℝ) 12) :
    Tendsto (fun n => (w n).A r) atTop (𝓝 1) := by
  have hh := ((h.edge_slope hr).mul h.cold).add_const 1
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (h.time n).ne',sub_add_cancel]

theorem edge_second (hr : r ∈ Icc (2:ℝ) 12) :
    Tendsto (fun n => (w n).B r/t n) atTop (𝓝 (k*middle g r)) := by
  let F (n : ℕ) (x : ℝ) := -((w n).B x/t n)
  let G (n : ℕ) (x : ℝ) := k*(w n).A x/((e n).g x*x^2)
  have hk := h.positive
  have ha := h.floor
  have hh : Tendsto (fun n => F n 12-F n r) atTop
      (𝓝 (∫ x in r..12, k*travel g x)) := by
    refine derivative_limit (G := G) (M := k*2/(α/25)) hr.2 (by positivity) ?_ ?_
    · filter_upwards [h.late] with n hn
      have ht := h.time n
      constructor
      · intro x hx
        have hp : 1 < x := by linarith [hr.1,hx.1]
        have hx' := zero_lt_one.trans hp
        have hg := ((e n).speed_bounds hp).1
        exact ((continuousAt_const.mul ((w n).dA (h.profile n) hp).continuousAt).div
          (((e n).dg hp).continuousAt.mul (continuousAt_id.pow 2)) (by dsimp; positivity)).continuousWithinAt
      intro x hx
      have he := hr.1.trans hx.1
      have hp : 1 < x := by linarith
      have hg := ((e n).speed_bounds hp).1
      have hx' := zero_lt_one.trans hp
      constructor
      · apply (((w n).dB (h.profile n) hp).div_const (t n)).neg.congr_deriv
        unfold G
        field_simp
      unfold G
      rw [abs_div,abs_of_pos (by positivity : 0 < (e n).g x*x^2),abs_mul,abs_of_pos hk]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((w n).bounds (h.profile n) hk hn ⟨hp,hx.2⟩).1 hk.le)
        (by positivity) (((h.profile n).middle_floor he).trans
          (le_mul_of_one_le_right hg.le (one_le_pow₀ hp.le)))
    intro x hx
    have he := hr.1.trans hx.1
    have hx' : 0 < x := by linarith
    have hg : 0 < g x := (by positivity : 0 < α/25).trans_le
      (ge_of_tendsto (h.speed x he) (.of_forall fun n => (h.profile n).middle_floor he))
    have hu := ((h.edge_first ⟨he,hx.2⟩).const_mul k).div ((h.speed x he).mul_const (x^2))
      (by positivity)
    rw [travel,← mul_div_assoc]
    exact hu
  rw [intervalIntegral.integral_const_mul] at hh
  rw [middle,mul_add]
  apply ((h.tail.const_mul k).add hh).congr'
  filter_upwards with n
  have ht := h.time n
  unfold F
  rw [((w n).start_values (h.profile n)).2.1]
  field_simp
  ring

theorem edge_limit :
    Tendsto (fun n => (1-(w n).E 2)/t n^2) atTop (𝓝 (edgePart g k)) := by
  let F (n : ℕ) (x : ℝ) := (w n).E x/t n^2
  let G (n : ℕ) (x : ℝ) := 4*x^3*((w n).B x/t n)^2
  have hk := h.positive
  have ha := h.floor
  have hh : Tendsto (fun n => F n 12 - F n 2) atTop
      (𝓝 (∫ x in (2:ℝ)..12, 4*x^3*(k*middle g x)^2)) := by
    refine derivative_limit (G := G) (M := 4*12^3*(middleC α*k)^2)
      (by norm_num) (by positivity) ?_ ?_
    · filter_upwards [h.late] with n hn
      have ht := h.time n
      constructor
      · intro x hx
        have hp : 1 < x := by linarith [hx.1]
        have hc := ((w n).dB (h.profile n) hp).continuousAt
        unfold G
        apply ContinuousAt.continuousWithinAt
        fun_prop
      intro x hx
      have hp : 1 < x := by linarith [hx.1]
      have hx' := zero_lt_one.trans hp
      constructor
      · apply (((w n).dE (h.profile n) hp).div_const (t n^2)).congr_deriv
        unfold G
        ring
      have hu := ((w n).middle_values (h.profile n) hk hn hx).2
      have hv : |(w n).B x/t n| ≤ middleC α*k := by
        rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
      unfold G
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hx.2 3) (by norm_num))
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2)
        (sq_nonneg _) (by norm_num)
    exact fun _ hx => ((h.edge_second hx).pow 2).const_mul _
  apply (hh.sub ((h.tail.const_mul (144*k)).pow 2)).congr'
  filter_upwards with n
  have ht := h.time n
  unfold F
  rw [((w n).start_values (h.profile n)).2.2,static]
  field_simp
  ring

end Track
end Inner
end HawkingRadiation.ReferenceWave
