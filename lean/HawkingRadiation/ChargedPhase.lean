import HawkingRadiation.ChargedCore

/-! # The charged core and its shifted terminal row -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

variable {e : Exterior} {k t α δ r s N D ρ : ℝ}

namespace Probe
variable (w : Probe e t k D N)

variable (h : CoreData e t α δ ρ)
include h

theorem start_values : w.A 12 = 1 ∧ w.B 12 = k*t*lead e.g 12 ∧
    w.E 12 = 1 + (static e k t)^2 := by
  have he := w.area h
  simp only [wedge,z,v,Solution.field,Solution.velocity] at he
  have ha : w.A 12 = 1 := by
    simp only [A,shifted,target,z,v,Solution.mix,Wave.combine,Solution.field,Solution.velocity,
      Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    linear_combination -144*he
  have hb : w.B 12 = k*t*lead e.g 12 := by
    simp only [B,shifted,target,z,v,Solution.mix,Wave.combine,Solution.field,Solution.velocity,
      Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      static]
    linear_combination -144*k*t*lead e.g 12*he
  exact ⟨ha,hb,by rw [E_eq,ha,hb,static]; ring⟩

theorem dA (hr : 1 < r) :
    HasDerivAt w.A (k*t*r^2*w.B r/e.g r) r := by
  have ht := h.time
  have hx := zero_lt_one.trans hr
  have hd := lt_mul_of_one_lt_right ht hr
  apply (((hasDerivAt_id' r).fun_pow 2).fun_mul
    ((w.shifted.dv hd (ht.trans hd)).comp r ((hasDerivAt_id' r).const_mul t))).congr_deriv
  simp only [B,thermal,mul_div_cancel_left₀ _ ht.ne',Function.comp_apply,Nat.cast_ofNat,
    Nat.reduceSub,pow_one]
  field_simp
  ring

theorem dB (hr : 1 < r) :
    HasDerivAt w.B (-(k*t*w.A r/(e.g r*r^2))) r := by
  have ht := h.time
  have hx := zero_lt_one.trans hr
  apply (((w.shifted.du (lt_mul_of_one_lt_right ht hr)).comp r
    ((hasDerivAt_id' r).const_mul t)).neg).congr_deriv
  rw [thermal,mul_div_cancel_left₀ _ ht.ne',A]
  field_simp

theorem dE (hr : 1 < r) : HasDerivAt w.E (4*r^3*w.B r^2) r := by
  have ht := h.time
  have hx := zero_lt_one.trans hr
  have hd := lt_mul_of_one_lt_right ht hr
  apply (((hasDerivAt_id' r).fun_pow 4).fun_mul
    ((w.shifted.denergy hd (ht.trans hd)).comp r ((hasDerivAt_id' r).const_mul t))).congr_deriv
  simp only [B,Wave.energy,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

theorem coreA (hs : start δ ≤ s) :
    HasDerivAt (fun x => w.A (rad δ x)) (-k*rad δ s^4*w.B (rad δ s)) s := by
  have hp := (h.region hs).1
  have hg := (e.speed_bounds hp).1
  have ht := h.time
  apply (h.harmonic hs (w.dA h hp)).congr_deriv
  field_simp

theorem coreB (hs : start δ ≤ s) :
    HasDerivAt (fun x => w.B (rad δ x)) (k*w.A (rad δ s)) s := by
  have hp := (h.region hs).1
  have hx := zero_lt_one.trans hp
  have hg := (e.speed_bounds hp).1
  have ht := h.time
  apply (h.harmonic hs (w.dB h hp)).congr_deriv
  field_simp

theorem limit_E : Tendsto w.E (𝓝[>] 1) (𝓝 (Complex.normSq w.target)) := by
  have ht := h.time
  have hu : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hv : Tendsto (fun r : ℝ => t*r) (𝓝[>] 1) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_one] using hu.const_mul t
    · filter_upwards [self_mem_nhdsWithin] with r hr using lt_mul_of_one_lt_right ht hr
  have hp := (FreeEnd.direction w.incoming (by norm_num) w.target.im (-w.target.re)).comp hv
  have hz : Tendsto (fun r => w.shifted.energy (t*r)) (𝓝[>] 1)
      (𝓝 (Complex.normSq w.target)) := by
    rw [Complex.normSq_apply]
    rw [neg_sq,add_comm,sq,sq] at hp
    apply hp.congr'
    exact .of_forall fun _ => (w.Q.mix_energy _ _ _).symm
  have hh := (hu.pow 4).mul hz
  rw [one_pow,one_mul] at hh
  exact hh

theorem identity :
    IntegrableOn (w.dissipation δ) (Ioi (start δ)) ∧
    (∫ s in Ioi (start δ), w.dissipation δ s) =
      (w.E 2-Complex.normSq w.target)/t := by
  let F (s : ℝ) := -(w.E (rad δ s))/t
  have hd (s : ℝ) (hs : start δ ≤ s) : HasDerivAt F (w.dissipation δ s) s := by
    apply (((w.dE h (h.region hs).1).comp s (h.drad hs)).neg.div_const t).congr_deriv
    have ht := h.time
    unfold dissipation
    field_simp
  have hc := (hd _ le_rfl).continuousAt.continuousWithinAt (s := Ici (start δ))
  have hd' (s : ℝ) (hs : s ∈ Ioi (start δ)) := hd s (le_of_lt hs)
  have hp (s : ℝ) (hs : s ∈ Ioi (start δ)) : 0 ≤ w.dissipation δ s := by
    have hx := Density.W_pos (h.start_pos.trans hs)
    have hr := zero_lt_one.trans (h.region (le_of_lt hs)).1
    have ha := e.A_pos (r := 1) le_rfl
    unfold dissipation
    positivity
  have hh : Tendsto F atTop (𝓝 (-Complex.normSq w.target/t)) :=
    (((w.limit_E h).comp (rad_tendsto h.charge.1)).neg.div_const _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd' hp hh,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd' hp hh]
  unfold F
  rw [at_start h.charge.1]
  ring

variable (hk : 0 < k) (hc : k*t ≤ ρ/144)
include hk hc

theorem bounds (hr : r ∈ Ioc (1:ℝ) 12) :
    |w.A r| ≤ 2 ∧ |w.B r| ≤ 2 ∧ |r^2*w.B r| ≤ 2 := by
  have ht := h.time
  have hu : MonotoneOn w.E (Ioc 1 12) :=
    mono_of_deriv (convex_Ioc 1 12) fun x hx =>
      ⟨_,w.dE h hx.1,by have := zero_lt_one.trans hx.1; positivity⟩
  have he := hu hr (right_mem_Ioc.mpr (by norm_num)) hr.2
  rw [(w.start_values h).2.2,w.E_eq] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.static_small hk hc) 2
  rw [sq_abs] at hh
  have hf := mul_le_mul_of_nonneg_right (one_le_pow₀ hr.1.le (n := 4)) (sq_nonneg (w.B r))
  have h₀ : |r^2*w.B r| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [he,hh,sq_nonneg (w.A r),
      sq_nonneg (r^2*w.B r+1),sq_nonneg (r^2*w.B r-1)]
  refine ⟨?_,?_,h₀⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (w.A r),sq_nonneg (w.B r)]

end Probe

namespace Probe
variable (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k) (hc : k*t ≤ 1/144)
include h hk hc

theorem static_denom (hn : N ∈ Ioc (0:ℝ) 2) :
    |w.d-Complex.normSq w.target| ≤ denomError*k^2*t^2 := by
  have ht := h.time
  have hh : k*t ≤ 1/24 := by linarith
  have he : Complex.normSq w.target - w.L =
      2*static e k t*(w.z.re*w.v.re+w.z.im*w.v.im)+(static e k t)^2*Complex.normSq w.v := by
    simp only [target,L,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have h₀ := (w.contracts h).rows.2
  have h₁ := (w.contracts h).cross.trans (Real.sqrt_le_one.mpr
    (sub_le_self _ (Complex.normSq_nonneg _)))
  have h₂ : |(w.M.re-static e k t)*(w.z.re*w.v.re+w.z.im*w.v.im)| ≤
      (144*diskBound (1/2)+1152)*k^2*t^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans (w.static_error h hk hh)
  have h₃ := (mul_le_of_le_one_right (Complex.normSq_nonneg w.M) h₀).trans (w.impedance h hk hh).1
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) (h.static_bound hk) 2
  rw [sq_abs] at h₄
  have h₅ := (mul_le_of_le_one_right (sq_nonneg _) h₀).trans h₄
  have h₆ := mul_le_mul_of_nonneg_left hn.2 (show 0 ≤ 2*k^2*t^2 by positivity)
  have h₇ := mul_nonneg (show 0 ≤ 2*k^2*t^2 by positivity) hn.1.le
  have hp := C_pos
  rw [denomError,abs_le]
  constructor <;> linarith only [he,w.expansion h,h₃,h₅,h₆,h₇,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,mul_nonneg (Complex.normSq_nonneg w.M) (Complex.normSq_nonneg w.v),
    mul_nonneg (sq_nonneg (static e k t)) (Complex.normSq_nonneg w.v),
    show 0 ≤ C*k^2*t^2 by positivity,sq_nonneg (k*t)]

end Probe
namespace Probe
variable (w : Probe e t k D N) (h : CoreData e t α δ ρ) (hk : 0 < k) (hc : k*t ≤ ρ/144)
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
  have hm' : 2*k*t/(α/25*4) * (12-r) ≤ 125/α*k*t := by
    field_simp
    linarith [hr.1]
  have hv := varying (F := w.B) (C := 2*k*t/(α/25*4)) hr.2 fun x hx => by
    have hg := h.middle_floor (hr.1.trans hx.1)
    have hg' := (e.speed_bounds (hw x hx).1).1
    have hp := mul_pos hg' (pow_pos (zero_lt_one.trans (hw x hx).1) 2)
    refine ⟨_,w.dB h (hw x hx).1,?_⟩
    rw [abs_neg,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (mul_pos hk ht)]
    apply div_le_div₀ (by positivity) _ (by positivity)
      (mul_le_mul hg (by nlinarith [hr.1,hx.1] : (4:ℝ) ≤ x^2) (by norm_num) hg'.le)
    exact (mul_le_mul_of_nonneg_left (w.bounds h hk hc (hw x hx)).1
      (mul_pos hk ht).le).trans_eq (by ring)
  rw [(w.start_values h).1,abs_sub_comm] at hu
  rw [(w.start_values h).2.1,abs_sub_comm] at hv
  have he := (abs_sub_abs_le_abs_sub _ _).trans (hv.trans hm')
  have hl := (h.travel_bound (r := 12) (by norm_num)).2
  rw [abs_of_nonneg (mul_nonneg (mul_pos hk ht).le hl.1)] at he
  have hh : k*t*lead e.g 12 ≤ 3/α*k*t :=
    (mul_le_mul_of_nonneg_left hl.2 (mul_pos hk ht).le).trans (by field_simp; norm_num)
  unfold middleC
  exact ⟨(hu.trans hm).trans (by linarith only [mul_pos hk ht]),
    by
      simp only [div_eq_mul_inv] at he hh ⊢
      linarith only [he,hh,mul_pos hk ht,show 0 ≤ k*t*α⁻¹ by positivity]⟩

theorem edge_variation :
    |w.E 2-(1+(static e k t)^2)| ≤ 69120*(middleC α)^2*k^2*t^2 := by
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
  rw [(w.start_values h).2.2,abs_sub_comm] at hh
  exact hh.trans_eq (by ring)

end Probe

namespace Probe
variable (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k) (hc : k*t ≤ 1/144)
include h hk hc

theorem edge_loss :
    |w.E 2-1| ≤ (69120*(middleC α)^2+144^2)*k^2*t^2 := by
  have hh := w.edge_variation h hk hc
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.static_bound hk) 2
  rw [sq_abs] at he
  rw [abs_le]
  constructor <;> linarith only [he,(abs_le.mp hh).1,(abs_le.mp hh).2,sq_nonneg (static e k t)]

end Probe

namespace Probe
variable (w : Probe e t k D N) (h : CoreData e t α δ ρ) (hk : 0 < k) (hc : k*t ≤ ρ/144)
include h hk hc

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

end Probe

end HawkingRadiation.Charged
