import HawkingRadiation.ReferenceWaveHarmonic

/-! # Static shift of the evaluation row

Evaluate the incoming field plus a real multiple of the incoming
velocity. This absorbs the static outer delay in the leading phase.
The imaginary part of the outgoing impedance and the static error
affect the squared denominator by only a quadratic amount.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer Throat

variable {e : Exterior} {k t α δ μ r s N D : ℝ}

def denomError := 2*(144*diskBound (1/2)+1152) + C + 144^2

namespace AtCut
variable (w : AtCut e t k D N)

def target := w.z + (static e k t : ℂ)*w.v
def shifted := w.Q.mix w.target.im (-w.target.re)
def A (r : ℝ) := r^2*w.shifted.v (t*r)
def B (r : ℝ) := -w.shifted.u (t*r)
def E (r : ℝ) := r^4*w.shifted.energy (t*r)

theorem E_eq (r : ℝ) : w.E r = w.A r^2 + r^4*w.B r^2 := by
  rw [E,A,B,Wave.energy]
  ring

variable (h : Profile e t α δ μ)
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
  apply (harmonic h hs (w.dA h hp)).congr_deriv
  field_simp

theorem coreB (hs : start δ ≤ s) :
    HasDerivAt (fun x => w.B (rad δ x)) (k*w.A (rad δ s)) s := by
  have hp := (h.region hs).1
  have hx := zero_lt_one.trans hp
  have hg := (e.speed_bounds hp).1
  have ht := h.time
  apply (harmonic h hs (w.dB h hp)).congr_deriv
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

def dissipation (δ s : ℝ) := 4 * (rad δ s)^3 * w.B (rad δ s)^2 * W s / e.A 1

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

variable (hk : 0 < k) (hc : k*t ≤ 1/144)
include hk hc

theorem bounds (hr : r ∈ Ioc (1:ℝ) 12) :
    |w.A r| ≤ 2 ∧ |w.B r| ≤ 2 ∧ |r^2*w.B r| ≤ 2 := by
  have ht := h.time
  have hu : MonotoneOn w.E (Ioc 1 12) :=
    mono_of_deriv (convex_Ioc 1 12) fun x hx =>
      ⟨_,w.dE h hx.1,by have := zero_lt_one.trans hx.1; positivity⟩
  have he := hu hr (right_mem_Ioc.mpr (by norm_num)) hr.2
  rw [(w.start_values h).2.2,w.E_eq] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) ((h.static_bound hk).trans
    (by linarith : 144*k*t ≤ 1)) 2
  rw [sq_abs] at hh
  have hf := mul_le_mul_of_nonneg_right (one_le_pow₀ hr.1.le (n := 4)) (sq_nonneg (w.B r))
  have h₀ : |r^2*w.B r| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [he,hh,sq_nonneg (w.A r),
      sq_nonneg (r^2*w.B r+1),sq_nonneg (r^2*w.B r-1)]
  refine ⟨?_,?_,h₀⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (w.A r),sq_nonneg (w.B r)]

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

end AtCut
end HawkingRadiation.ReferenceWave
