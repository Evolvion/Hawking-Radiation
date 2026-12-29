import HawkingRadiation.TransitionRealizeData

/-! # Bounds for the lapse and redshifted charge -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response.Realize.Direction
open Freedom.Inner (quad)

variable (p : Direction) {r ε : ℝ}

theorem quad_tail {u : ℝ → ℝ} (hu : ∀ s, p.b < s → u s = 0) (hr : p.b ≤ r) :
    quad u r = quad u p.b := by
  rw [quad,quad,intervalIntegral.integral_of_le (p.outer.le.trans hr),
    intervalIntegral.integral_of_le p.outer.le]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc le_rfl hr) ?_
  rintro s ⟨hs,hb⟩
  exact hu s (lt_of_not_ge (fun h => hb ⟨hs.1,h⟩))

theorem c_right {s : ℝ} (hs : p.b < s) : p.c s = 0 :=
  (p.support s (fun h => hs.not_ge h.2)).1

theorem A_right (ε : ℝ) (hr : p.b ≤ r) : p.A ε r = 1 := by
  rw [A,p.quad_tail (fun _ hs => p.c_right hs) hr]
  ring

theorem Z_right (ε : ℝ) (hr : p.b ≤ r) : p.Z ε r = p.Z ε p.b := by
  have hh (s : ℝ) (hs : p.b < s) : p.source ε s = 0 := by
    obtain ⟨hc,hd⟩ := p.support s (fun h => hs.not_ge h.2)
    simp [source,hc,hd]
  rw [Z,p.quad_tail hh hr]
  rfl

theorem quad_bounds {u : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (hu : ∀ s, s ∉ Icc p.a p.b → u s = 0) (hb : ∀ s ∈ Icc p.a p.b, |u s| ≤ M)
    (hr : 1 ≤ r) : |quad u r| ≤ M*p.b := by
  have aux (x : ℝ) (hx : 1 ≤ x) (hxb : x ≤ p.b) : |quad u x| ≤ M*p.b := by
    have hh : ∀ s ∈ uIoc (1:ℝ) x, ‖u s‖ ≤ M := by
      intro s _
      rw [Real.norm_eq_abs]
      by_cases hs : s ∈ Icc p.a p.b
      · exact hb s hs
      rw [hu s hs,abs_zero]
      exact hm
    rw [quad,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    exact mul_le_mul_of_nonneg_left (by linarith) hm
  rcases le_total r p.b with h|h
  · exact aux r hr h
  rw [p.quad_tail (fun s hs => hu s (fun hh => hs.not_ge hh.2)) h]
  exact aux _ p.outer.le le_rfl

theorem c_integral : 0 ≤ quad p.c p.b ∧ quad p.c p.b ≤ p.M*p.b := by
  have hp := intervalIntegral.integral_nonneg (μ := volume) p.outer.le
    (fun s _ => (p.pos s).1)
  refine ⟨hp,(le_abs_self _).trans (p.quad_bounds p.cap_pos.le (fun s hs =>
    (p.support s hs).1) ?_ p.outer.le)⟩
  intro s hs
  rw [abs_of_nonneg (p.pos s).1]
  exact (le_add_of_nonneg_right (p.pos s).2).trans (p.cap s hs)

theorem c_prefix (r : ℝ) : 0 ≤ quad p.c r ∧ quad p.c r ≤ quad p.c p.b := by
  rcases le_total r 1 with h|h
  · have hh : quad p.c r = 0 := by
      rw [quad,intervalIntegral.integral_symm,intervalIntegral.integral_of_le h,
        setIntegral_eq_zero_of_forall_eq_zero (fun s hs =>
          (p.support s (fun hh => (hs.2.trans_lt p.start).not_ge hh.1)).1),neg_zero]
    rw [hh]
    exact ⟨le_rfl,p.c_integral.1⟩
  refine ⟨intervalIntegral.integral_nonneg h (fun s _ => (p.pos s).1),?_⟩
  rcases le_total r p.b with hr|hr
  · exact intervalIntegral.integral_mono_interval le_rfl h hr
      (Eventually.of_forall fun s => (p.pos s).1) (p.smooth_c.continuous.intervalIntegrable _ _)
  exact (p.quad_tail (fun _ hs => p.c_right hs) hr).le

theorem mass_cost : p.M*p.b + 6*p.b^2*p.M*p.b = p.L := by unfold L; ring

namespace Small
variable {p : Direction} (h : p.Small ε)
include h

theorem tiny : p.L*ε < 1/32 := by
  have hh := h.thermal.trans p.temp.2
  unfold K at hh
  linarith

theorem A_loss (r : ℝ) : 0 ≤ 1 - p.A ε r ∧ 1 - p.A ε r ≤ p.L*ε := by
  have hu := p.c_prefix r
  have hc : quad p.c p.b ≤ p.L := by
    refine p.c_integral.2.trans ?_
    rw [← p.mass_cost]
    have := p.cap_pos
    have := p.b_pos
    exact le_add_of_nonneg_right (by positivity)
  have he := h.positive
  unfold A
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu.2 he.le]
  · linarith only [mul_le_mul_of_nonneg_left hc he.le,mul_nonneg he.le hu.1]

theorem A_bounds (r : ℝ) : p.A ε r ∈ Icc (1/2:ℝ) 1 :=
  ⟨by linarith [(h.A_loss r).2,h.tiny],by linarith [(h.A_loss r).1]⟩

theorem A_pos (r : ℝ) : 0 < p.A ε r := lt_of_lt_of_le (by norm_num) (h.A_bounds r).1

theorem lower_bound (hr : 1 < r) : |p.lower ε r| ≤ 1 := by
  have hf := rn_speed_bounds (show p.τ ∈ Ioc (0:ℝ) 1 from ⟨p.temp.1,p.temp.2.le⟩) hr
  rw [lower,abs_le]
  exact ⟨by linarith [hf.1,h.thermal,p.temp.2],by linarith [hf.2.1,mul_pos p.K_pos h.positive]⟩

theorem source_bound (hr : r ∈ Icc p.a p.b) :
    |p.source ε r| ≤ 6*p.b^2*p.M := by
  have hh := p.start.trans_le hr.1
  have hp := zero_lt_one.trans hh
  have hc := (p.pos r).1
  have hd := (p.pos r).2
  have hm := p.cap r hr
  have hu : |r^2-5*r^2*p.lower ε r| ≤ 6*r^2 := by
    have hu := abs_le.mp (h.lower_bound hh)
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg r,
      mul_le_mul_of_nonneg_left hu.1 (sq_nonneg r),mul_le_mul_of_nonneg_left hu.2 (sq_nonneg r)]
  unfold source
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hc,abs_of_nonneg (by positivity : 0 ≤ 2*r^2*p.d r)]
  refine (add_le_add (mul_le_mul_of_nonneg_right hu hc) (le_refl _)).trans ?_
  have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr.2 2)
    (by norm_num : (0:ℝ) ≤ 6)
  refine le_trans ?_ (mul_le_mul hi hm (add_nonneg hc hd) (by positivity))
  linarith only [mul_nonneg (sq_nonneg r) hd]

theorem charge_error (hr : 1 ≤ r) : |p.Z ε r - (1-p.τ)| ≤ p.L*ε := by
  have he := h.positive
  have hm := p.cap_pos
  have hz : |quad (p.source ε) r| ≤ 6*p.b^2*p.M*p.b := by
    refine p.quad_bounds (by positivity) ?_ (fun _ hs => h.source_bound hs) hr
    intro s hs
    obtain ⟨hc,hd⟩ := p.support s hs
    simp [source,hc,hd]
  rw [Z,p.A_left,show 1-ε*quad p.c p.b-p.τ+ε*quad (p.source ε) r-(1-p.τ) =
    (-ε*quad p.c p.b)+ε*quad (p.source ε) r by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_neg,abs_of_pos he,abs_of_nonneg p.c_integral.1,abs_mul,abs_of_pos he]
  exact (add_le_add (mul_le_mul_of_nonneg_left p.c_integral.2 he.le)
    (mul_le_mul_of_nonneg_left hz he.le)).trans_eq (by rw [← p.mass_cost]; ring)

theorem charge_lower (hr : 1 ≤ r) : 1-p.τ ≤ 2*p.Z ε r := by
  have hc := h.charge
  unfold K at hc
  linarith only [hc,(abs_le.mp (h.charge_error hr)).1,p.temp.2]

theorem Z_pos (hr : 1 ≤ r) : 0 < p.Z ε r := by linarith [h.charge_lower hr,p.temp.2]

end Small
end HawkingRadiation.Response.Realize.Direction
