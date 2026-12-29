import HawkingRadiation.ReferenceWaveShift
import HawkingRadiation.ReferenceWaveOuterFlux

/-! # The shifted phase through the matter layer

Up to an error bounded by a constant times k²ts, the second
coordinate equals sin(ks) plus kt times the harmonic shift. This
estimate is uniform as the charged interval opens at s of order t.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer Throat

variable {e : Exterior} {k t α δ μ r s N D : ℝ}

def middleC (α : ℝ) := 1 + 500/α
def coreC (α : ℝ) := 2*middleC α + 2
def phaseC (α : ℝ) := 15*coreC α/α + 500*middleC α/α + 2*middleC α + 1/α

namespace AtCut
variable (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k) (hc : k*t ≤ 1/144)
include h hk hc

theorem middle_values (hr : r ∈ Icc (2:ℝ) 12) :
    |w.A r-1| ≤ middleC α*k*t ∧ |w.B r| ≤ middleC α*k*t := by
  have ht := h.time
  have ha := h.positive
  have hm : 2*k*t/(α/25) * (12-r) ≤ 500/α*k*t := by
    field_simp
    linarith [hr.1]
  have hw (x : ℝ) (hx : x ∈ Icc r 12) : x ∈ Ioc (1:ℝ) 12 :=
    ⟨by linarith [hr.1,hx.1],hx.2⟩
  have hu := varying (F := w.A) (C := 2*k*t/(α/25)) hr.2 fun x hx => by
    have hg := h.middle_floor (hr.1.trans hx.1)
    have hg' := (e.speed_bounds (hw x hx).1).1
    refine ⟨_,w.dA h (hw x hx).1,?_⟩
    rw [mul_assoc (k*t),abs_div,abs_of_pos hg',abs_mul,abs_of_pos (mul_pos hk ht)]
    apply div_le_div₀ (by positivity) _ (by positivity) hg
    exact (mul_le_mul_of_nonneg_left (w.bounds h hk hc (hw x hx)).2.2
      (mul_pos hk ht).le).trans_eq (by ring)
  have hv := varying (F := w.B) (C := 2*k*t/(α/25)) hr.2 fun x hx => by
    have hg := h.middle_floor (hr.1.trans hx.1)
    have hg' := (e.speed_bounds (hw x hx).1).1
    have hp := mul_pos hg' (pow_pos (zero_lt_one.trans (hw x hx).1) 2)
    refine ⟨_,w.dB h (hw x hx).1,?_⟩
    rw [abs_neg,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (mul_pos hk ht)]
    apply div_le_div₀ (by positivity) _ (by positivity)
      (hg.trans (le_mul_of_one_le_right hg'.le (one_le_pow₀ (hw x hx).1.le)))
    exact (mul_le_mul_of_nonneg_left (w.bounds h hk hc (hw x hx)).1
      (mul_pos hk ht).le).trans_eq (by ring)
  rw [(w.start_values h).1,abs_sub_comm] at hu
  rw [(w.start_values h).2.1,abs_sub_comm] at hv
  have he := (abs_sub_abs_le_abs_sub _ _).trans (hv.trans hm)
  rw [abs_of_nonneg (mul_nonneg (mul_pos hk ht).le h.lead_mem.1)] at he
  unfold middleC
  exact ⟨(hu.trans hm).trans (by linarith only [mul_pos hk ht]),
    by linarith only [he,mul_le_of_le_one_right (mul_pos hk ht).le h.lead_mem.2]⟩

theorem edge_loss :
    |w.E 2-1| ≤ (69120*(middleC α)^2+144^2)*k^2*t^2 := by
  have ht := h.time
  have hh := varying (F := w.E) (C := 4*12^3*(middleC α*k*t)^2)
    (by norm_num : (2:ℝ) ≤ 12) fun x hx => by
      have hp : 1 < x := by linarith [hx.1]
      have hp' := zero_lt_one.trans hp
      refine ⟨_, w.dE h hp,?_⟩
      rw [abs_of_nonneg (by positivity)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (w.middle_values h hk hc hx).2 2
      rw [sq_abs] at hh
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hx.2 3)
        (by norm_num)) hh (sq_nonneg _) (by norm_num)
  rw [(w.start_values h).2.2] at hh
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.static_bound hk) 2
  rw [sq_abs] at he
  rw [abs_le]
  constructor <;> linarith only [he,(abs_le.mp hh).1,(abs_le.mp hh).2,sq_nonneg (static e k t)]

theorem edge_phase :
    |w.B 2-k*t*lead e.g 2| ≤ 250*middleC α/α*k^2*t^2 := by
  have ht := h.time
  have ha := h.positive
  have hm : 0 ≤ middleC α := by unfold middleC; positivity
  let f (x : ℝ) := -(k*t*w.A x/(e.g x*x^2))
  have hd (x : ℝ) (hx : x ∈ Icc (2:ℝ) 12) : HasDerivAt w.B (f x) x :=
    w.dB h (by linarith [hx.1])
  have hg (x : ℝ) (hx : x ∈ Icc (2:ℝ) 12) : α/25 ≤ e.g x*x^2 :=
    (h.middle_floor hx.1).trans (le_mul_of_one_le_right
      ((by positivity : 0 ≤ α/25).trans (h.middle_floor hx.1))
      (one_le_pow₀ (by linarith [hx.1] : 1 ≤ x)))
  have hi : IntervalIntegrable f volume 2 12 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro x hx
    have hg' := (e.dg (r := x) (by linarith [hx.1])).continuousAt
    have h₀ := (w.dA h (r := x) (by linarith [hx.1])).continuousAt
    have hp := (by positivity : 0 < α/25).trans_le (hg x hx)
    exact (continuousAt_const.mul h₀ |>.div (hg'.mul (continuousAt_id.pow 2))
      hp.ne' |>.neg).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w.B)
    (fun x hx => hd x (by rwa [uIcc_of_le (by norm_num : (2:ℝ) ≤ 12)] at hx)) hi
  rw [(w.start_values h).2.1] at he
  have hj := (h.travel_bound (r := 2) le_rfl).1
  have hh : |∫ x in (2:ℝ)..12, f x - (-(k*t))*travel e.g x| ≤
      250*middleC α/α*k^2*t^2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 25*middleC α/α*k^2*t^2) ?_).trans_eq (by norm_num; ring)
    rw [uIoc_of_le (by norm_num : (2:ℝ) ≤ 12)]
    intro x hx
    have hx' := Ioc_subset_Icc_self hx
    have hp := (by positivity : 0 < α/25).trans_le (hg x hx')
    have hu := (w.middle_values h hk hc hx').1
    unfold f
    rw [Real.norm_eq_abs,travel,show -(k*t*w.A x/(e.g x*x^2)) - -(k*t)*(1/(e.g x*x^2)) =
      -(k*t)*(w.A x-1)/(e.g x*x^2) by ring,abs_div,abs_of_pos hp,abs_mul,abs_neg,
      abs_of_pos (mul_pos hk ht)]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu (mul_pos hk ht).le)
      (by positivity) (hg x hx')).trans_eq (by ring)
  rw [intervalIntegral.integral_sub hi
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (2:ℝ) ≤ 12)).mpr
      (hj.mono_set Ioc_subset_Ioi_self)).const_mul _),
    intervalIntegral.integral_const_mul,he,
    ← intervalIntegral.integral_Ioi_sub_Ioi hj (by norm_num : (2:ℝ) ≤ 12)] at hh
  unfold lead at *
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem core_linear (hs : start δ ≤ s) : |w.B (rad δ s)| ≤ coreC α*k*s := by
  have hu := varying (F := fun u => w.B (rad δ u)) (C := 2*k) hs fun x hx => by
    refine ⟨_,w.coreB h hx.1,?_⟩
    rw [abs_mul,abs_of_pos hk]
    have hr := h.region hx.1
    exact (mul_le_mul_of_nonneg_left (w.bounds h hk hc
      (r := rad δ x) ⟨hr.1,by linarith [hr.2]⟩).1 hk.le).trans_eq (mul_comm ..)
  rw [at_start h.charge.1] at hu
  have ha := h.positive
  have hm : 0 ≤ middleC α := by unfold middleC; positivity
  have hv := (w.middle_values h hk hc (r := 2) (by norm_num)).2
  have he := mul_le_mul_of_nonneg_left (h.start_mem.1.trans hs) (mul_nonneg hm hk.le)
  unfold coreC
  linarith only [hu,hv,he,abs_sub_abs_le_abs_sub (w.B (rad δ s)) (w.B 2),
    mul_nonneg hk.le h.start_pos.le]

theorem rotation (hs : start δ ≤ s) :
    |w.B (rad δ s) - (w.B 2*cos (k*(s-start δ))+w.A 2*sin (k*(s-start δ)))| ≤
      15*coreC α/α*k^2*t*s := by
  let F (u : ℝ) := w.B (rad δ u)*cos (k*(s-u)) + w.A (rad δ u)*sin (k*(s-u))
  have ht := h.time
  have ha := h.positive
  have hp : 0 ≤ coreC α := by unfold coreC middleC; positivity
  have hu := varying (F := F) (C := 15*coreC α/α*k^2*t) hs fun x hx => by
    have hd := ((hasDerivAt_id' x).const_sub s).const_mul k
    refine ⟨-(k*(rad δ x^4-1)*w.B (rad δ x)*sin (k*(s-x))),?_,?_⟩
    · apply (((w.coreB h hx.1).fun_mul hd.cos).fun_add
        ((w.coreA h hx.1).fun_mul hd.sin)).congr_deriv
      ring
    · have hr := h.region hx.1
      have hr' := zero_lt_one.trans hr.1
      have hf : rad δ x ^ 4 - 1 ≤ 15*(rad δ x-1) := by
        have h₃ := pow_le_pow_left₀ hr'.le hr.2 3
        have h₂ := pow_le_pow_left₀ hr'.le hr.2 2
        have hg : rad δ x^3+rad δ x^2+rad δ x+1 ≤ 15 := by linarith [hr.2]
        linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hr.1.le)]
      have hh := one_le_pow₀ hr.1.le (n := 4)
      rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hh))]
      refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left hf hk.le) (w.core_linear h hk hc hx.1)
          (abs_nonneg _) (mul_nonneg hk.le (mul_nonneg (by norm_num)
            (sub_nonneg.mpr hr.1.le)))).trans ?_)
      exact (show k*(15*(rad δ x-1))*(coreC α*k*x) =
        15*coreC α*k^2*((rad δ x-1)*x) by ring).trans_le
        ((mul_le_mul_of_nonneg_left (h.rad_bound hx.1) (by positivity)).trans_eq (by ring))
  have he : F s = w.B (rad δ s) := by simp [F]
  rw [he,show F (start δ) = w.B 2*cos (k*(s-start δ))+w.A 2*sin (k*(s-start δ))
    by simp only [F,at_start h.charge.1]] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_self _ h.start_pos.le) (by positivity))

theorem shifted_phase (hs : start δ ≤ s) :
    |w.B (rad δ s)-sin (k*s)-k*t*shift e t δ| ≤ phaseC α*k^2*t*s := by
  let p := k*(s-start δ)
  have hp : 0 ≤ p := mul_nonneg hk.le (sub_nonneg.mpr hs)
  have hu : p ≤ k*s := mul_le_mul_of_nonneg_left (sub_le_self _ h.start_pos.le) hk.le
  have ha := h.positive
  have hm : 0 ≤ middleC α := by unfold middleC; positivity
  have ht := h.time
  have h₀ := w.rotation h hk hc hs
  have he := mul_le_mul_of_nonneg_left (h.start_mem.1.trans hs)
    (show 0 ≤ 500*middleC α/α*k^2*t by positivity)
  have h₁ : |w.B 2-k*t*lead e.g 2| ≤ 500*middleC α/α*k^2*t*s :=
    (w.edge_phase h hk hc).trans ((by ring : 250*middleC α/α*k^2*t^2 =
      500*middleC α/α*k^2*t*(t/2)).trans_le he)
  have hr := w.middle_values h hk hc (r := 2) (by norm_num)
  have h₂ := mul_le_mul hr.2 ((Outer.cos_linear hp).trans hu) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul hr.1 ((abs_sin_le_abs.trans_eq (abs_of_nonneg hp)).trans hu)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂ h₃
  have h₄ : |(sin (k*s)-k*s)-(sin p-p)| ≤ 1/α*k^2*t*s := by
    refine (varying (F := fun u => sin u - u) (C := k*s) hu (fun x hx =>
      ⟨_,(hasDerivAt_sin x).fun_sub (hasDerivAt_id' x),
        (Outer.cos_linear (hp.trans hx.1)).trans hx.2⟩)).trans ?_
    rw [show k*s-p = k*start δ by unfold p; ring]
    have hpos := h.start_pos.trans_le hs
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.start_mem.2 hk.le)
      (mul_pos hk hpos).le).trans_eq (by ring)
  rw [shift,show k*t*(lead e.g 2-start δ/t) = k*t*lead e.g 2-k*start δ by field_simp,
    phaseC,abs_le]
  unfold p at h₂ h₃ h₄
  constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,(abs_le.mp h₄).2]

end AtCut
end HawkingRadiation.ReferenceWave
