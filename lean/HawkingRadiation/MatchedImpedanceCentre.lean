import HawkingRadiation.MatchedImpedancePower

/-! # The disk centre and static harmonic delay at a variable cut -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Matched

open Transfer MeasureTheory

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

open ReferenceWave

def staticShift (e : Exterior) (b k t : ℝ) :=
  (cut b)^2*k*t*lead e.g (cut b)

namespace Profile
variable (h : Profile e α β b δ μ) (hs : e.τ = 4*π*t)
include h hs

theorem tail_travel {r : ℝ} (hr : t*cut b ≤ r) :
    IntegrableOn (travel (thermal e t)) (Ioi r) ∧
      lead (thermal e t) r ∈ Icc 0 (1/(1/2*r)) := by
  have ha := (h.inside hs).trans_le hr
  have ht := h.time hs
  exact travel_control (ht.trans ha) (by norm_num)
    (fun _ hx => ((thermal_speed e ht).diff (ha.trans hx)).continuousAt.continuousWithinAt)
    (fun _ hx => h.half hs (hr.trans hx.le))

theorem cut_lead : lead e.g (cut b) = t * lead (thermal e t) (t*cut b) := by
  have ht := h.time hs
  have he := integral_comp_mul_left_Ioi' (travel (thermal e t)) (cut b) ht
  rw [smul_eq_mul] at he
  rw [lead,lead,← he,← mul_assoc,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [travel,thermal,mul_div_cancel_left₀ _ ht.ne']
  field_simp

theorem cut_lead_mem : lead e.g (cut b) ∈ Icc (0:ℝ) 1 := by
  have ht := h.time hs
  have hp := h.cut_pos
  rw [h.cut_lead hs]
  have hu := (h.tail_travel hs (r := t*cut b) le_rfl).2
  exact ⟨mul_nonneg ht.le hu.1,(mul_le_mul_of_nonneg_left hu.2 ht.le).trans
    (by field_simp; linarith only [h.cut_ge])⟩

theorem static_bound (hk : 0 < k) : |staticShift e b k t| ≤ (cut b)^2*k*t := by
  have ht := h.time hs
  rw [staticShift,abs_of_nonneg (mul_nonneg (by positivity) (h.cut_lead_mem hs).1)]
  exact mul_le_of_le_one_right (by positivity) (h.cut_lead_mem hs).2

end Profile

namespace Row
variable (w : Row e t b k D N) (h : Profile e α β b δ μ) (hs : e.τ = 4*π*t)
    (hk : 0 < k) {B : ℝ}
include h hs hk

theorem centre (hb : t*cut b ≤ B) (hb' : k*B = 1/2) :
    |θ w.w (t*cut b) B - staticShift e b k t| ≤ 8*(cut b)^2*k^2*t^2 := by
  have ht := h.time hs
  have hg := thermal_speed e ht
  have hg' (x : ℝ) (hx : x ∈ Icc (t*cut b) B) := h.half hs hx.1
  have hu (x : ℝ) (hx : x ∈ Icc (t*cut b) B) :
      5/6 ≤ w.w.u x := w.reflect.field_floor hg hk (h.inside hs) (by norm_num) hg' hb'.le hx
  have hp (x : ℝ) (hx : x ∈ Icc (t*cut b) B) : 0 < w.w.u x := by linarith [hu x hx]
  have he (x : ℝ) (hx : x ∈ Icc (t*cut b) B) :
      |kernel w.w x - travel (thermal e t) x| ≤ 8*k^2 := by
    have hx' := ht.trans ((h.inside hs).trans_le hx.1)
    have h₀ := hg.pos ((h.inside hs).trans_le hx.1)
    have h₁ := hp x hx
    have h₂ := hu x hx
    have h₃ := w.reflect.field_lower hg hk (h.inside hs) (by norm_num) hg' hx
    have h₄ := w.reflect.field_le_one hg (h.inside hs) hx.1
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
  have hi := (Reflecting.kernel_continuous hg (h.inside hs) hp).intervalIntegrable_of_Icc hb
    (μ := volume)
  have ht' := (h.tail_travel hs (r := t*cut b) le_rfl).1
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
    (ht'.mono_set Ioc_subset_Ioi_self)
  have hv : |∫ x in (t*cut b)..B, kernel w.w x-travel (thermal e t) x| ≤ 4*k := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 8*k^2) ?_).trans ?_
    · rw [uIoc_of_le hb]
      intro x hx
      rw [Real.norm_eq_abs]
      exact he x (Ioc_subset_Icc_self hx)
    · rw [abs_of_nonneg (sub_nonneg.mpr hb)]
      linarith only [congrArg (fun z => 8*k*z) hb',
        show 0 ≤ k^2*t*cut b by have := h.cut_pos; positivity]
  rw [intervalIntegral.integral_sub hi hj,← intervalIntegral.integral_Ioi_sub_Ioi ht' hb] at hv
  have hv' : |lead (thermal e t) B| ≤ 4*k := by
    have hc := (h.tail_travel hs hb).2
    have hb₀ := ht.trans ((h.inside hs).trans_le hb)
    rw [abs_of_nonneg hc.1]
    exact hc.2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  unfold lead at hv'
  rw [θ,staticShift,h.cut_lead hs,lead,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hv).1
    (show 0 ≤ k*t^2*(cut b)^2 by positivity),mul_le_mul_of_nonneg_left (abs_le.mp hv).2
      (show 0 ≤ k*t^2*(cut b)^2 by positivity),mul_le_mul_of_nonneg_left (abs_le.mp hv').1
        (show 0 ≤ k*t^2*(cut b)^2 by positivity),mul_le_mul_of_nonneg_left (abs_le.mp hv').2
          (show 0 ≤ k*t^2*(cut b)^2 by positivity)]

theorem static_error (hc : k*(t*cut b) ≤ 1/2) :
    |w.M.re-staticShift e b k t| ≤ ((cut b)^2*diskBound (1/2)+8*(cut b)^2)*k^2*t^2 := by
  let B := 1/2/k
  have hb : t*cut b ≤ B := (le_div_iff₀ hk).mpr (by linarith)
  have hb' : k*B = 1/2 := mul_div_cancel₀ _ hk.ne'
  have hu := w.core.outgoing.disk_at_cut w.reflect (thermal_speed e (h.time hs)) hk (h.inside hs)
    hb (by norm_num : (0:ℝ) < 1/2) (fun _ hx => h.half hs hx.1) hb'
  have hd : 0 ≤ diskBound (1/2) := by unfold diskBound; positivity
  change Complex.normSq (w.M - (θ w.w (t*cut b) B : ℂ)) ≤ _ at hu
  rw [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re] at hu
  have he : |w.M.re - θ w.w (t*cut b) B| ≤ (cut b)^2*diskBound (1/2)*k^2*t^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hu,sq_nonneg (w.M - (θ w.w (t*cut b) B : ℂ)).im]
  exact (abs_sub_le _ (θ w.w (t*cut b) B) _).trans
    ((add_le_add he (w.centre h hs hk hb hb')).trans_eq (by ring))

end Row
end HawkingRadiation.Matched
