import HawkingRadiation.ReferenceWaveDenominator

/-! # Harmonic time at the matching sphere

The disk centre can be replaced to quadratic accuracy by the static
harmonic time to infinity. In particular no rate of convergence of
the mass parameter is used in this step.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer

variable {e : Exterior} {k t α δ μ r x b N D : ℝ}

def travel (g : ℝ → ℝ) (r : ℝ) := 1/(g r*r^2)
def lead (g : ℝ → ℝ) (r : ℝ) := ∫ x in Ioi r, travel g x
def shift (e : Exterior) (t δ : ℝ) := lead e.g 2 - start δ/t
def static (e : Exterior) (k t : ℝ) := 144*k*t*lead e.g 12

theorem travel_control {g : ℝ → ℝ} {a : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hc : ContinuousOn g (Ioi r)) (hg : ∀ x, r < x → a ≤ g x) :
    IntegrableOn (travel g) (Ioi r) ∧ lead g r ∈ Icc 0 (1/(a*r)) := by
  have hh := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr).const_mul (1/a)
  have he : (∫ x in Ioi r, 1/a*x^(-2:ℝ)) = 1/(a*r) := by
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num [rpow_neg hr.le,div_eq_mul_inv,mul_comm]
  have hv : ContinuousOn (travel g) (Ioi r) := by
    intro x hx
    have hg' := ha.trans_le (hg x hx)
    have hx' := hr.trans hx
    exact continuousWithinAt_const.div ((hc x hx).mul
      (continuousWithinAt_id.pow 2)) (by dsimp; positivity)
  have hu (x : ℝ) (hx : x ∈ Ioi r) : 0 ≤ travel g x ∧ travel g x ≤ 1/a*x^(-2:ℝ) := by
    have hx' := hr.trans hx
    have hp := ha.trans_le (hg x hx)
    rw [travel,rpow_neg hx'.le,rpow_two,← div_eq_mul_inv,div_div]
    exact ⟨by positivity,one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (hg x hx) (sq_nonneg _))⟩
  have hi := Integrable.mono' hh (hv.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      (Real.norm_of_nonneg (hu x hx).1).trans_le (hu x hx).2)
  exact ⟨hi,integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun x hx => (hu x hx).1),(integral_mono_ae hi hh ((ae_restrict_mem measurableSet_Ioi).mono
    fun x hx => (hu x hx).2)).trans_eq he⟩

namespace Profile
variable (h : Profile e t α δ μ)
include h

theorem travel_bound (hr : 2 ≤ r) :
    IntegrableOn (travel e.g) (Ioi r) ∧ lead e.g r ∈ Icc 0 (1/(α/25*r)) :=
  travel_control (by linarith) (div_pos h.positive (by norm_num))
    (fun _ hx => (e.dg (lt_of_lt_of_le (by linarith : 1 < r) (le_of_lt hx))).continuousAt.continuousWithinAt)
    (fun _ hx => h.middle_floor (hr.trans hx.le))

theorem travel_tail (hr : t*12 ≤ r) :
    IntegrableOn (travel (thermal e t)) (Ioi r) ∧
      lead (thermal e t) r ∈ Icc 0 (1/(1/2*r)) := by
  have ha := h.wall.trans_le hr
  exact travel_control (h.time.trans ha) (by norm_num)
    (fun _ hx => ((thermal_speed e h.time).diff (ha.trans hx)).continuousAt.continuousWithinAt)
    (fun _ hx => h.half (hr.trans hx.le))

theorem lead_scale :
    lead e.g 12 = t * lead (thermal e t) (t*12) := by
  have ht := h.time
  have he := integral_comp_mul_left_Ioi' (travel (thermal e t)) 12 ht
  rw [smul_eq_mul] at he
  rw [lead,lead,← he,← mul_assoc,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [travel,thermal,mul_div_cancel_left₀ _ ht.ne']
  field_simp

theorem lead_mem : lead e.g 12 ∈ Icc (0:ℝ) 1 := by
  have ht := h.time
  rw [h.lead_scale]
  have hu := (h.travel_tail (r := t*12) le_rfl).2
  exact ⟨mul_nonneg ht.le hu.1,(mul_le_mul_of_nonneg_left hu.2 ht.le).trans
    (by field_simp; norm_num)⟩

theorem shift_bound : |shift e t δ| ≤ 14/α := by
  have ht := h.time
  have ha := h.positive
  have hu := (h.travel_bound (r := 2) le_rfl).2
  have hv : start δ/t ≤ 1/α := by
    rw [div_le_div_iff₀ ht ha,one_mul]
    exact (le_div_iff₀ ha).mp h.start_mem.2
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg hu.1,abs_of_pos (div_pos h.start_pos ht)]
  exact (add_le_add hu.2 hv).trans (by field_simp; norm_num)

theorem static_bound (hk : 0 < k) : |static e k t| ≤ 144*k*t := by
  have ht := h.time
  rw [static,abs_of_nonneg (mul_nonneg (by positivity) h.lead_mem.1)]
  exact mul_le_of_le_one_right (by positivity) h.lead_mem.2

end Profile

namespace AtCut
variable (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
include h hk

theorem centre (hb : t*12 ≤ b) (hb' : k*b = 1/2) :
    |θ w.w (t*12) b - static e k t| ≤ 1152*k^2*t^2 := by
  have ht := h.time
  have hg := thermal_speed e ht
  have hg' (x : ℝ) (hx : x ∈ Icc (t*12) b) := h.half hx.1
  have hu (x : ℝ) (hx : x ∈ Icc (t*12) b) :
      5/6 ≤ w.w.u x := w.reflect.field_floor hg hk h.wall (by norm_num) hg' hb'.le hx
  have hp (x : ℝ) (hx : x ∈ Icc (t*12) b) : 0 < w.w.u x := by linarith [hu x hx]
  have he (x : ℝ) (hx : x ∈ Icc (t*12) b) :
      |kernel w.w x - travel (thermal e t) x| ≤ 8*k^2 := by
    have hx' := ht.trans (h.wall.trans_le hx.1)
    have h₀ := hg.pos (h.wall.trans_le hx.1)
    have h₁ := hp x hx
    have h₂ := hu x hx
    have h₃ := w.reflect.field_lower hg hk h.wall (by norm_num) hg' hx
    have h₄ := w.reflect.field_le_one hg h.wall hx.1
    have h₅ : 1-w.w.u x^2 ≤ 2*k^2*x^2 := by
      norm_num at h₃
      nlinarith only [h₃,sq_nonneg (w.w.u x-1),sq_nonneg (k*x)]
    have h₆ : 1/4 ≤ thermal e t x*w.w.u x^2 :=
      (by norm_num : (1:ℝ)/4 ≤ 1/2*(5/6)^2).trans (mul_le_mul (hg' x hx)
        (pow_le_pow_left₀ (by norm_num) h₂ 2) (sq_nonneg _) h₀.le)
    rw [kernel,travel,abs_le]
    constructor <;> field_simp <;>
      linarith only [h₄,sq_nonneg (w.w.v x),h₅,mul_le_mul_of_nonneg_left h₆
        (show 0 ≤ 8*k^2*x^2 by positivity),sq_nonneg (k*x)]
  have hi := (Reflecting.kernel_continuous hg h.wall hp).intervalIntegrable_of_Icc hb
    (μ := volume)
  have ht' := (h.travel_tail (r := t*12) le_rfl).1
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (ht'.mono_set Ioc_subset_Ioi_self)
  have hv : |∫ x in (t*12)..b, kernel w.w x-travel (thermal e t) x| ≤ 4*k := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 8*k^2) ?_).trans ?_
    · rw [uIoc_of_le hb]
      intro x hx
      rw [Real.norm_eq_abs]
      exact he x (Ioc_subset_Icc_self hx)
    · rw [abs_of_nonneg (sub_nonneg.mpr hb)]
      linarith only [congrArg (fun z => 8*k*z) hb',
        show 0 ≤ k^2*t by positivity]
  rw [intervalIntegral.integral_sub hi hj,← intervalIntegral.integral_Ioi_sub_Ioi ht' hb] at hv
  have hv' : |lead (thermal e t) b| ≤ 4*k := by
    have hc := (h.travel_tail hb).2
    have hb₀ := ht.trans (h.wall.trans_le hb)
    rw [abs_of_nonneg hc.1]
    exact hc.2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  unfold lead at hv'
  rw [θ,static,h.lead_scale,lead,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hv).1
    (show 0 ≤ k*t^2 by positivity),mul_le_mul_of_nonneg_left (abs_le.mp hv).2
      (show 0 ≤ k*t^2 by positivity),mul_le_mul_of_nonneg_left (abs_le.mp hv').1
        (show 0 ≤ k*t^2 by positivity),mul_le_mul_of_nonneg_left (abs_le.mp hv').2
          (show 0 ≤ k*t^2 by positivity)]

theorem static_error (hc : k*t ≤ 1/24) :
    |w.M.re-static e k t| ≤ (144*diskBound (1/2)+1152)*k^2*t^2 := by
  let b := 1/2/k
  have hb : t*12 ≤ b := (le_div_iff₀ hk).mpr (by linarith)
  have hb' : k*b = 1/2 := mul_div_cancel₀ _ hk.ne'
  have hu := w.outgoing.disk_at_cut w.reflect (thermal_speed e h.time) hk h.wall
    hb (by norm_num : (0:ℝ) < 1/2) (fun _ hx => h.half hx.1) hb'
  have hd : 0 ≤ diskBound (1/2) := by unfold diskBound; positivity
  change Complex.normSq (w.M - (θ w.w (t*12) b : ℂ)) ≤ _ at hu
  rw [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re] at hu
  have he : |w.M.re - θ w.w (t*12) b| ≤ 144*diskBound (1/2)*k^2*t^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hu,sq_nonneg (w.M - (θ w.w (t*12) b : ℂ)).im]
  exact (abs_sub_le _ (θ w.w (t*12) b) _).trans
    ((add_le_add he (w.centre h hk hb hb')).trans_eq (by ring))

end AtCut
end HawkingRadiation.ReferenceWave
