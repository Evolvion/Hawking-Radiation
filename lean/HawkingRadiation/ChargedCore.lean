import HawkingRadiation.ChargedStaticData

/-! # Spherical row for a charged exterior

The exact core ends at radius two. The parameter ρ gives the speed
floor ρ/2 outside the cut. For a full charged exterior ρ = 1. The
inner row estimates also apply to a matched exterior with smaller ρ.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave

structure CoreData (e : Exterior) (t α δ : ℝ) (ρ : ℝ := 1) : Prop where
  positive : 0 < α
  unit : α ≤ 1
  floor : α ≤ e.A 1
  charge : δ ∈ Ioc (0:ℝ) (1/4)
  charge_eq : δ * e.A 1 = 4*π*t
  core : ∀ r ∈ Icc (1:ℝ) 2, e.f r = Layer.RN δ r ∧ e.A r = e.A 1
  middle_floor : ∀ {r : ℝ}, 2 ≤ r → α/25 ≤ e.g r
  half : ∀ {r : ℝ}, t*12 ≤ r → ρ/2 ≤ thermal e t r
  time : 0 < t

variable {e : Exterior} {t α δ k r s N D b ρ : ℝ}

namespace CoreData
section
variable (h : CoreData e t α δ ρ)
include h

theorem wall : t < t*12 := lt_mul_of_one_lt_right h.time (by norm_num)

theorem start_mem : start δ ∈ Icc (t/2) (t/α) := by
  have hδ := h.charge.1
  have ha := h.positive
  have hp := e.A_pos (r := 1) le_rfl
  have hx := h.charge_eq
  have hu := mul_le_mul_of_nonneg_left (e.lapse_le_one (r := 1) le_rfl) hδ.le
  unfold start
  constructor
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [← one_div,le_sub_comm,div_le_iff₀ (by positivity)]
    have hb : 4*π*t ≤ δ := by linarith
    have hc : 1+δ ≤ 2 := by linarith [h.charge.2]
    linarith only [mul_le_mul hb hc (by positivity) hδ.le]
  · rw [div_le_div_iff₀ (by positivity) ha]
    have hl := log_le_sub_one_of_pos (show 0 < 1+δ by positivity)
    exact (mul_le_mul (by linarith : log (1+δ) ≤ δ) h.floor ha.le hδ.le).trans_eq
      (hx.trans (by ring))

theorem start_pos : 0 < start δ := (half_pos h.time).trans_le h.start_mem.1

theorem region (hs : start δ ≤ s) : rad δ s ∈ Ioc (1:ℝ) 2 := by
  have hp := h.start_pos.trans_le hs
  have hδ := h.charge.1
  refine ⟨rad_gt hδ hp,?_⟩
  have he : δ ≤ exp (4*π*s)-1 := by
    rw [le_sub_iff_add_le,add_comm]
    exact (log_le_iff_le_exp (by positivity)).mp
      (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hs)
  rw [rad]
  linarith [(div_le_one (Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity))).mpr he]

theorem rad_bound (hs : start δ ≤ s) : (rad δ s-1)*s ≤ t/α := by
  have hp := h.start_pos.trans_le hs
  have ha := h.positive
  have hδ := h.charge.1
  rw [rad,add_sub_cancel_left,div_mul_eq_mul_div,
    div_le_div_iff₀ (Spectrum.exp_sub_one_pos (by positivity)) ha]
  have hu := mul_le_mul_of_nonneg_left h.floor hδ.le
  have hv := mul_le_mul_of_nonneg_right hu hp.le
  rw [h.charge_eq] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left (add_one_le_exp (4*π*s)) h.time.le]

theorem speed_rad (hs : start δ ≤ s) :
    e.g (rad δ s) * (rad δ s)^2 = t^2 * W s / e.A 1 := by
  have hr := h.region hs
  have hx := zero_lt_one.trans hr.1
  have hp := h.start_pos.trans_le hs
  have ha := e.A_pos (r := 1) le_rfl
  have hd := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  have he := h.core (rad δ s) ⟨hr.1.le,by linarith [hr.2]⟩
  rw [Exterior.g,he.1,he.2,Layer.RN,W]
  field_simp
  unfold rad
  field_simp
  linear_combination exp (4*π*s) * (δ*e.A 1 + 4*π*t) * h.charge_eq

theorem drad (hs : start δ ≤ s) :
    HasDerivAt (rad δ) (-(t * W s / e.A 1)) s := by
  have hp := h.start_pos.trans_le hs
  have ha := e.A_pos (r := 1) le_rfl
  have hd := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  apply (((hasDerivAt_const s δ).fun_div
    (((hasDerivAt_id' s).const_mul (4*π)).exp.sub_const 1) hd.ne').const_add 1).congr_deriv
  unfold W
  field_simp
  linear_combination -4*π*exp (4*π*s) * h.charge_eq

theorem travel_bound (hr : 2 ≤ r) :
    IntegrableOn (travel e.g) (Ioi r) ∧ lead e.g r ∈ Icc 0 (1/(α/25*r)) :=
  travel_control (by linarith) (div_pos h.positive (by norm_num))
    (fun _ hx => (e.dg (lt_of_lt_of_le (by linarith : 1 < r) (le_of_lt hx))).continuousAt.continuousWithinAt)
    (fun _ hx => h.middle_floor (hr.trans hx.le))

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

theorem harmonic {F : ℝ → ℝ} {d : ℝ} (hs : start δ ≤ s)
    (hd : HasDerivAt F d (rad δ s)) :
    HasDerivAt (fun u => F (rad δ u)) (d * (-(e.g (rad δ s)*(rad δ s)^2/t))) s := by
  apply (hd.comp s (h.drad hs)).congr_deriv
  rw [h.speed_rad hs]
  have ht := h.time
  field_simp


theorem static_small (hk : 0 < k) (hc : k*t ≤ ρ/144) : |static e k t| ≤ 1 := by
  have ht := h.time
  have hρ : 0 < ρ := by linarith only [hc,mul_pos hk ht]
  have hg (x : ℝ) (hx : 12 < x) : ρ/2 ≤ e.g x := by
    have hh := h.half (mul_le_mul_of_nonneg_left hx.le ht.le)
    rwa [thermal,mul_div_cancel_left₀ _ ht.ne'] at hh
  have hu := (travel_control (by norm_num : (0:ℝ) < 12) (half_pos hρ)
    (g := e.g) (fun x hx => (e.dg (r := x) (by linarith [mem_Ioi.mp hx])).continuousAt.continuousWithinAt)
    hg).2
  rw [static,abs_of_nonneg (mul_nonneg (by positivity) hu.1)]
  refine (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 144*k*t)).trans ?_
  field_simp
  linarith

end

variable (h : CoreData e t α δ)
include h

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

theorem static_bound (hk : 0 < k) : |static e k t| ≤ 144*k*t := by
  have ht := h.time
  rw [static,abs_of_nonneg (mul_nonneg (by positivity) h.lead_mem.1)]
  exact mul_le_of_le_one_right (by positivity) h.lead_mem.2


end CoreData

structure Probe (e : Exterior) (t k D N : ℝ) extends AtCut e t k D N

open ReferenceWave.AtCut
namespace Probe
variable (w : Probe e t k D N)

variable (h : CoreData e t α δ) (hk : 0 < k) (hN : N ∈ Ioc (0:ℝ) 2)
include h

theorem contracts : Contractive w.z w.v := w.incoming.contracts h.time h.wall

omit h in
theorem area (h' : CoreData e t α δ ρ) : wedge w.z w.v = -(1/12)^2 := by
  have ht := h'.time
  rw [z,v,w.incoming.area ht h'.wall]
  field_simp

theorem imag : w.M.im = (k*(t*12))^2*N := by
  rw [M,w.outgoing.M_im h.time.le h.wall,w.density]

theorem expansion : w.d - w.L =
    2*w.M.re*(w.z.re*w.v.re+w.z.im*w.v.im) +
      Complex.normSq w.M*Complex.normSq w.v + 2*k^2*t^2*N := by
  have he := normSq_identity 1 w.M w.z w.v
  rw [one_mul,w.area h,show wedge 1 w.M = w.M.im by simp [wedge],w.imag h] at he
  rw [d,he,L]
  simp only [rowNorm,Complex.normSq_apply,Complex.one_re,Complex.one_im]
  ring

include hN

theorem floor : 1/20736 ≤ w.d := by
  have hm : 0 ≤ w.M.im := by
    rw [w.imag h]
    exact mul_nonneg (sq_nonneg _) hN.1.le
  have he := flux_floor (w.contracts h).rows.2 hm (by rw [w.area h]; norm_num)
  rw [w.area h] at he
  exact (by norm_num : (1:ℝ)/20736 = (-(1/12:ℝ)^2)^2).trans_le he

include hk

omit hN in
theorem formula : D = N / w.d := by
  refine w.spectrum.symm.trans ?_
  rw [w.outgoing.wall_eq h.time hk h.wall,w.density]
  rfl

include w in
theorem power : D ∈ Ioc (0:ℝ) 41472 := by
  have hp := w.floor h hN
  have hd : 0 < w.d := by linarith
  simp only [w.formula h hk]
  exact ⟨div_pos hN.1 hd,(div_le_iff₀ hd).mpr (by linarith [hN.2])⟩

theorem difference : (D-N)/t = D*((1-w.d)/t) := by
  have hp := w.floor h hN
  have hd : 0 < w.d := by linarith
  simp only [w.formula h hk]
  field_simp

omit hN in
theorem impedance (hc : k*t ≤ 1/24) :
    Complex.normSq w.M ≤ (C-4)*(k*t)^2 ∧ |w.M.re| ≤ C*k*t := by
  have ht := h.time
  have ha : t*12 ≤ 1/2/k := (le_div_iff₀ hk).mpr (by linarith)
  have he := w.outgoing.impedance_bound w.reflect (thermal_speed e ht) hk h.wall ha
    (by norm_num : (0:ℝ) < 1/2) (fun _ hx => h.half hx.1) (mul_div_cancel₀ _ hk.ne')
  have hh : Complex.normSq w.M ≤ (C-4)*(k*t)^2 := he.trans_eq (by unfold C; ring)
  refine ⟨hh,(Complex.abs_re_le_norm _).trans ?_⟩
  have hp := C_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq]
  exact hh.trans ((mul_le_mul_of_nonneg_right
    (show C-4 ≤ C^2 by nlinarith [C_ge]) (sq_nonneg (k*t))).trans_eq (by ring))

theorem error (hc : k*t ≤ 1/24) :
    |(w.d-w.L)/t| ≤ 2*C*k*√(1-w.L) + C*k^2*t := by
  have ht := h.time
  have hm := w.impedance h hk hc
  have hv := (w.contracts h).rows.2
  have hx := (w.contracts h).cross
  have hn := hN.1
  have hp := C_pos
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,w.expansion h]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg w.M) (Complex.normSq_nonneg w.v)),
    abs_of_nonneg (by positivity : 0 ≤ 2*k^2*t^2*N)]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hm.2 (by norm_num : (0:ℝ) ≤ 2))
    hx (abs_nonneg _) (by positivity)
  have hf := (mul_le_of_le_one_right (Complex.normSq_nonneg _) hv).trans hm.1
  unfold L
  linarith only [he,hf,mul_le_mul_of_nonneg_left hN.2 (show 0 ≤ 2*k^2*t^2 by positivity)]


end Probe

namespace Probe
variable (w : Probe e t k D N) (h : CoreData e t α δ) (hk : 0 < k)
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

end Probe

end HawkingRadiation.Charged
