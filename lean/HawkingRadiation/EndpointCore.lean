import HawkingRadiation.Throat
import HawkingRadiation.Barrier

/-! # The finite inner endpoint from the field equations

A cancellation in the derivative of r j controls the pressure and the
geometric cap together. In particular we need neither the scaled limit of
f nor a uniform positive lower bound on the lapse at the horizon.
-/

noncomputable section

open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Exterior

variable (e : Exterior) {r s : ℝ}

/-- Integrate a linear upper bound on the derivative. The function only
needs to be continuous at the horizon. -/
private theorem polynomial_majorant {F : ℝ → ℝ} {a b : ℝ} (hr : 1 ≤ r)
    (hc : ContinuousOn F (Icc 1 r))
    (hd : ∀ s ∈ Ioo 1 r, ∃ d, HasDerivAt F d s ∧ d ≤ a + 2*b*(s-1)) :
    F r ≤ F 1 + a*(r-1) + b*(r-1)^2 := by
  let G := fun s => F s - (a*(s-1) + b*(s-1)^2)
  have h : ∀ s ∈ Ioo 1 r, ∃ d, HasDerivAt G d s ∧ d ≤ 0 := by
    intro s hs
    obtain ⟨d,hD,hb⟩ := hd s hs
    have hi := (hasDerivAt_id' s).sub_const 1
    refine ⟨_, hD.fun_sub ((hi.const_mul a).fun_add ((hi.fun_pow 2).const_mul b)), ?_⟩
    norm_num
    linarith
  have ha : AntitoneOn G (Icc 1 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 r)
    · unfold G
      fun_prop
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,hf,_⟩ := h s hs
      exact hf.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,hf,hb⟩ := h s hs
      rwa [hf.deriv]
  have hw := ha (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr
  unfold G at hw
  linarith only [hw]

theorem d_rj (hr : 1 < r) :
    HasDerivAt (fun x => x*e.j x)
      (2*e.A r + 4*e.redshift r - 2*e.A r*e.V r) r := by
  have hr0 : 0 < r := by linarith
  apply ((hasDerivAt_id' r).fun_mul (e.dj hr)).congr_deriv
  unfold j
  field_simp
  ring

/-- This quantity is τ plus an explicit quadratic remainder at r=1+t. -/
def allowance (r : ℝ) : ℝ := e.τ + 4*(r-1)*(e.τ + 7*(r-1))

theorem allowance_pos (hr : 1 ≤ r) : 0 < e.allowance r := by
  have ht := e.temperature.1
  have hu := sub_nonneg.mpr hr
  unfold allowance
  positivity

theorem allowance_mono (hs : 1 ≤ s) (hr : s ≤ r) : e.allowance s ≤ e.allowance r := by
  have ht := e.temperature.1
  have hu := sub_nonneg.mpr hs
  have hv := sub_nonneg.mpr (hs.trans hr)
  unfold allowance
  apply add_le_add_right
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem rj_upper (hr : 1 ≤ r) :
    r * e.j r ≤ e.allowance r + 2 * e.A r * (r-1) := by
  have hc : ContinuousOn (fun s => s*e.j s) (Icc 1 r) := by
    have h₁ := e.cf.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    have h₂ := e.cA.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    have h₃ := e.cP.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    unfold j redshift g
    fun_prop
  have h := polynomial_majorant (a := 2*e.A r + 4*(e.τ + 7*(r-1))) (b := 0) hr hc
  have hj : e.j 1 = e.τ := by simp [j,redshift,g,τ,e.horizon]
  suffices hh : r * e.j r ≤ 1*e.j 1 + (2*e.A r + 4*(e.τ+7*(r-1)))*(r-1) + 0*(r-1)^2 by
    rw [hj] at hh
    unfold allowance
    linarith only [hh]
  apply h
  intro s hs
  refine ⟨_, e.d_rj hs.1, ?_⟩
  have ha := e.lapse_mono (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hr) hs.2.le
  have hp := e.pressure_estimate hs.1.le
  have hv := mul_nonneg (e.A_pos hs.1.le).le (e.V_nonneg hs.1.le)
  unfold redshift
  unfold Q at hp
  linarith only [ha,hp,hv,hs.2]

theorem Dcore_upper (hr : 1 ≤ r) :
    e.Dcore r ≤ e.A r * e.allowance r * (r-1) + (e.A r)^2 * (r-1)^2 := by
  have hc : ContinuousOn e.Dcore (Icc 1 r) := by
    have h₁ := e.cf.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    have h₂ := e.cA.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    unfold Dcore potential g
    fun_prop
  have h := polynomial_majorant (a := e.A r*e.allowance r) (b := (e.A r)^2) hr hc
  rw [show e.Dcore 1 = 0 by simp [Dcore,potential,g,e.horizon], zero_add] at h
  apply h
  intro s hs
  refine ⟨_, e.dDcore hs.1, ?_⟩
  have ha := e.lapse_mono (mem_Ici.mpr hs.1.le) (mem_Ici.mpr hr) hs.2.le
  have hJ : e.Jcore s ≤ e.allowance r + 2*e.A r*(s-1) := by
    unfold Jcore
    have hg := mul_nonneg (show 0 ≤ s by linarith [hs.1]) (e.g_nonneg hs.1.le)
    linarith only [e.rj_upper hs.1.le, e.allowance_mono hs.1.le hs.2.le, hg,
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hs.1.le)]
  have hs₀ := sub_pos.mpr hs.1
  have h₁ := e.allowance_pos hr
  have h₂ := e.A_pos hr
  have h₃ := (mul_le_mul_of_nonneg_left hJ (e.A_pos hs.1.le).le).trans
    (mul_le_mul_of_nonneg_right ha (by positivity))
  linarith only [h₃]

/-- The unclipped pressure branch and the geometric cap, respectively. -/
def load (r : ℝ) : ℝ := r * (1 - e.f r + e.Q r)

def cut (r : ℝ) : ℝ := 2 * e.u r

def low (r : ℝ) : ℝ := min (e.load r) (e.cut r)

theorem load_lower (hr : 1 ≤ r) : 2 - e.allowance r / e.A r ≤ e.load r := by
  rw [sub_le_comm, le_div_iff₀ (e.A_pos hr)]
  have hj := e.rj_upper hr
  have hg := mul_nonneg (show 0 ≤ r by linarith) (e.g_nonneg hr)
  unfold j redshift g at hj
  unfold g at hg
  unfold load Q
  linarith only [hj,hg]

theorem cut_lower (hr : 1 < r) : 2 - e.allowance r / e.A r ≤ e.cut r := by
  rw [sub_le_comm, le_div_iff₀ (e.A_pos hr.le)]
  have ha := e.A_pos hr.le
  have ht := sub_pos.mpr hr
  have hd := e.Dcore_upper hr.le
  unfold Dcore potential g at hd
  have hs := sq_nonneg (r*e.A r*√(e.f r)-e.A r*(r-1))
  have hs' := congrArg (fun y => r^2*(e.A r)^2*y) (sq_sqrt (e.f_nonneg hr.le))
  apply le_of_mul_le_mul_left _ (mul_pos ha ht)
  unfold cut u
  linarith only [hs, hs', hd]

theorem low_lower (hr : 1 < r) : 2 - e.allowance r / e.A r ≤ e.low r :=
  le_min (e.load_lower hr.le) (e.cut_lower hr)

theorem low_le_maxLoad (hr : 1 < r) : e.low r ≤ e.L r (e.Z r) := by
  have hr0 : 0 < r := by linarith
  have hw : e.load r = e.M r + e.W r/r := by
    unfold load M W
    field_simp
  have hu : e.cut r = e.M r + e.cap r/r := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hr0.ne']
    unfold cut
    linarith only [e.cap_identity hr.le]
  unfold low L Z
  rw [hw,hu]
  rcases le_total (e.cap r) (max 0 (e.W r)) with h|h
  · rw [min_eq_left h]
    exact min_le_right _ _
  · rw [min_eq_right h]
    exact (min_le_left _ _).trans (add_le_add_right
      (div_le_div_of_nonneg_right (le_max_right _ _) hr0.le) _)

theorem dload (hr : 1 < r) : HasDerivAt e.load
    ((1-3*e.f r-e.Q r)*e.U r+2*e.V r) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  apply ((hasDerivAt_id' r).fun_mul
    (((e.df hr).const_sub 1).fun_add ((e.dP hr).const_mul (-2)))).congr_deriv
  unfold Q U V
  field_simp
  ring

theorem dcut (hr : 1 < r) : HasDerivAt e.cut
    ((2*e.E r-(1-√(e.f r))^2) / √(e.f r)) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  have hs := sqrt_pos.mpr hf
  apply (((hasDerivAt_id' r).fun_mul (((e.df hr).sqrt hf.ne').const_sub 1)).const_mul 2).congr_deriv
  field_simp
  linarith only [sq_sqrt hf.le]

theorem load_active (hr : 1 < r) (hr' : r ≤ 101/100) (h : e.load r ≤ e.cut r) :
    √(e.f r)*e.U r ≤ (1-3*e.f r-e.Q r)*e.U r + 2*e.V r := by
  have hr0 : 0 < r := by linarith
  have h₁ : 1-e.f r+e.Q r ≤ 2*(1-√(e.f r)) := by
    apply le_of_mul_le_mul_left _ hr0
    unfold load cut u at h
    linarith only [h]
  have h₂ : e.f r ≤ 1/16 := by
    have hu := (le_div_iff₀ hr0).mpr (show 15/16*r ≤ 1 by linarith)
    linarith only [hu, e.f_upper hr.le]
  have hs : √(e.f r) ≤ 1/4 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have h₃ : √(e.f r) ≤ 1-3*e.f r-e.Q r := by
    linarith only [h₁, sq_sqrt (e.f_nonneg hr.le),
      mul_le_mul_of_nonneg_right hs (sqrt_nonneg (e.f r))]
  linarith only [mul_le_mul_of_nonneg_right h₃ (e.U_nonneg hr), e.V_nonneg hr.le]

theorem cut_active (hr : 1 < r) (h : e.cut r ≤ e.load r) :
    √(e.f r)*e.U r ≤ (2*e.E r-(1-√(e.f r))^2) / √(e.f r) := by
  have hr0 : 0 < r := by linarith
  have h₁ : 2*(1-√(e.f r)) ≤ 1-e.f r+e.Q r := by
    apply le_of_mul_le_mul_left _ hr0
    unfold load cut u at h
    linarith only [h]
  have h₂ := e.fU hr
  have h₃ := e.Q_le hr.le
  unfold Q at h₁ h₃
  apply (le_div_iff₀ (sqrt_pos.mpr (e.f_pos hr))).mpr
  rw [mul_right_comm, ← sq, sq_sqrt (e.f_nonneg hr.le)]
  linarith only [h₁,h₂,h₃,sq_sqrt (e.f_nonneg hr.le)]

end HawkingRadiation.Exterior
