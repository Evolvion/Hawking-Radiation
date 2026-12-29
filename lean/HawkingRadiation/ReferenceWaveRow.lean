import HawkingRadiation.ReferenceWaveOrbit

/-! # Harmonic phase of the adjoint near the horizon

The normalized second coordinate V starts at zero at the outer cut.
Its growth on the core is at most k per unit harmonic time. In the
rotating frame, the error is bounded by k(r⁴−1)|V|, uniformly small
even near the junction with the core.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open Transfer Throat

variable {e : Exterior} {t α δ μ k r s : ℝ} {Q : Solution (thermal e t) k (Ioi t)}

def edge (α : ℝ) := 250/α

def linear (α : ℝ) := 2*edge α + 1

variable (h : Profile e t α δ μ) (hi : Incoming Q) (hk : 0 < k)
include h hi

theorem row_mem (hr : r ∈ Ioc (1:ℝ) 12) :
    energy Q r ∈ Icc (Complex.normSq (Q.field (t*12))) 1 :=
  hi.row_bounds h.time h.wall
    ⟨lt_mul_of_one_lt_right h.time hr.1,mul_le_mul_of_nonneg_left hr.2 h.time.le⟩

theorem row_bounds (hr : r ∈ Ioc (1:ℝ) 12) :
    |U Q r| ≤ 1 ∧ |V Q r| ≤ 1 ∧ |r^2*V Q r| ≤ 1 := by
  have hh := (row_mem h hi hr).2
  rw [energy_eq Q h.time] at hh
  have he := mul_le_mul_of_nonneg_right (one_le_pow₀ hr.1.le (n := 4)) (sq_nonneg (V Q r))
  have hp : |r^2*V Q r| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hh,sq_nonneg (U Q r),
      sq_nonneg (r^2*V Q r+1),sq_nonneg (r^2*V Q r-1)]
  refine ⟨?_,?_,hp⟩ <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (U Q r),sq_nonneg (V Q r)]

theorem row_start : U Q 12 = 1 ∧ V Q 12 = 0 ∧ energy Q 12 = 1 := by
  have hh := hi.row_at_wall h.time h.wall
  rw [rowB_eq Q h.time] at hh
  have hu : U Q 12 = 1 := hh.1
  have hv : V Q 12 = 0 := by linarith [hh.2]
  exact ⟨hu,hv,by rw [energy_eq Q h.time,hu,hv]; norm_num⟩

include hk

theorem middle (hr : r ∈ Icc (2:ℝ) 12) :
    |U Q r-1| ≤ edge α*k*t ∧ |V Q r| ≤ edge α*k*t := by
  have ht := h.time
  have ha := h.positive
  have hc : k*t/(α/25) * (12-r) ≤ edge α*k*t := by
    unfold edge
    field_simp
    linarith [hr.1]
  have hw (x : ℝ) (hx : x ∈ Icc r 12) : x ∈ Ioc (1:ℝ) 12 :=
    ⟨by linarith [hr.1,hx.1],hx.2⟩
  have hu := varying (F := U Q) (C := k*t/(α/25)) hr.2 fun x hx => by
    have hg := h.middle_floor (hr.1.trans hx.1)
    have hg' := (e.speed_bounds (hw x hx).1).1
    refine ⟨_,dU Q ht (hw x hx).1,?_⟩
    rw [mul_assoc (k*t),abs_div,abs_of_pos hg',abs_mul,abs_of_pos (mul_pos hk ht)]
    exact div_le_div₀ (by positivity)
      (mul_le_of_le_one_right (by positivity) (row_bounds h hi (hw x hx)).2.2)
      (by positivity) hg
  have hv := varying (F := V Q) (C := k*t/(α/25)) hr.2 fun x hx => by
    have hg := h.middle_floor (hr.1.trans hx.1)
    have hg' := (e.speed_bounds (hw x hx).1).1
    have hp := mul_pos hg' (pow_pos (zero_lt_one.trans (hw x hx).1) 2)
    refine ⟨_,dV Q ht (hw x hx).1,?_⟩
    rw [abs_neg,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (mul_pos hk ht)]
    exact div_le_div₀ (by positivity)
      (mul_le_of_le_one_right (by positivity) (row_bounds h hi (hw x hx)).1)
      (by positivity)
      (hg.trans (le_mul_of_one_le_right hg'.le (one_le_pow₀ (hw x hx).1.le)))
  rw [(row_start h hi).1,abs_sub_comm] at hu
  rw [(row_start h hi).2.1,zero_sub,abs_neg] at hv
  exact ⟨hu.trans hc,hv.trans hc⟩

theorem middle_loss : |(1-energy Q 2)/t| ≤ 69120*(edge α*k)^2*t := by
  have ht := h.time
  have hh := varying (F := energy Q) (C := 4*12^3*(edge α*k*t)^2)
    (by norm_num : (2:ℝ) ≤ 12) fun x hx => by
      have hp : 1 < x := by linarith [hx.1]
      have hp' := zero_lt_one.trans hp
      refine ⟨_, denergy Q ht hp,?_⟩
      rw [abs_of_nonneg (by positivity)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (middle h hi hk hx).2 2
      rw [sq_abs] at hh
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hx.2 3)
        (by norm_num)) hh (sq_nonneg _) (by norm_num)
  rw [(row_start h hi).2.2] at hh
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact hh.trans_eq (by ring)

omit hi hk in
theorem harmonic {F : ℝ → ℝ} {d : ℝ} (hs : start δ ≤ s)
    (hd : HasDerivAt F d (rad δ s)) :
    HasDerivAt (fun u => F (rad δ u)) (d * (-(e.g (rad δ s)*(rad δ s)^2/t))) s := by
  apply (hd.comp s (h.drad hs)).congr_deriv
  rw [h.speed_rad hs]
  have ht := h.time
  field_simp

omit hi hk in
theorem dVcore (Q : Solution (thermal e t) k (Ioi t)) (hs : start δ ≤ s) :
    HasDerivAt (fun u => V Q (rad δ u)) (k * U Q (rad δ s)) s := by
  have hr := (h.region hs).1
  have hp := (e.speed_bounds hr).1
  have hx := zero_lt_one.trans hr
  have ht := h.time
  apply (harmonic h hs (dV Q ht hr)).congr_deriv
  field_simp

omit hi hk in
theorem dUcore (Q : Solution (thermal e t) k (Ioi t)) (hs : start δ ≤ s) :
    HasDerivAt (fun u => U Q (rad δ u)) (-k * rad δ s^4 * V Q (rad δ s)) s := by
  have hr := (h.region hs).1
  have hp := (e.speed_bounds hr).1
  have ht := h.time
  apply (harmonic h hs (dU Q ht hr)).congr_deriv
  field_simp

omit hk in
theorem core_bounds (hs : start δ ≤ s) :
    |U Q (rad δ s)| ≤ 1 ∧ |V Q (rad δ s)| ≤ 1 :=
  let hr := h.region hs
  let hb := row_bounds h hi (r := rad δ s) ⟨hr.1,by linarith [hr.2]⟩
  ⟨hb.1,hb.2.1⟩

theorem linear_bound (hs : start δ ≤ s) : |V Q (rad δ s)| ≤ linear α*k*s := by
  have hh := varying (F := fun u => V Q (rad δ u)) (C := k) hs fun x hx => by
    refine ⟨_,dVcore h Q hx.1,?_⟩
    rw [abs_mul,abs_of_pos hk]
    exact mul_le_of_le_one_right hk.le (core_bounds h hi hx.1).1
  rw [at_start h.charge.1] at hh
  have hm := (middle h hi hk (r := 2) (by norm_num)).2
  have he : 0 ≤ edge α := div_nonneg (by norm_num) h.positive.le
  have hu := mul_le_mul_of_nonneg_left (h.start_mem.1.trans hs) (mul_nonneg he hk.le)
  unfold linear
  linarith only [hh,hm,hu,abs_sub_abs_le_abs_sub (V Q (rad δ s)) (V Q 2),
    mul_nonneg hk.le h.start_pos.le]

theorem phase_force (hs : start δ ≤ s) :
    k*(rad δ s ^ 4-1)*|V Q (rad δ s)| ≤ 15*linear α*k^2*t/α := by
  have hr := h.region hs
  have hp := zero_lt_one.trans hr.1
  have ha := h.positive
  have hu : rad δ s ^ 4 - 1 ≤ 15*(rad δ s-1) := by
    have hh := pow_le_pow_left₀ hp.le hr.2 3
    have hv := pow_le_pow_left₀ hp.le hr.2 2
    have hx : rad δ s^3+rad δ s^2+rad δ s+1 ≤ 15 := by linarith [hr.2]
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hr.1.le)]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hu hk.le) (linear_bound h hi hk hs)
    (abs_nonneg _) (mul_nonneg hk.le (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.1.le)))
  refine he.trans ?_
  have hc : 0 ≤ linear α := by unfold linear edge; positivity
  have hu' := mul_le_mul_of_nonneg_left (h.rad_bound hs)
    (show 0 ≤ 15*linear α*k^2 by positivity)
  simp only [div_eq_mul_inv] at hu' ⊢
  linarith only [hu']

theorem phase (hs : start δ ≤ s) :
    |V Q (rad δ s) - sin (k*s)| ≤
      (15*linear α*k^2*s/α + 2*edge α*k + k/α)*t := by
  let F (u : ℝ) := V Q (rad δ u)*cos (k*(s-u)) + U Q (rad δ u)*sin (k*(s-u))
  have hu := varying (F := F) (C := 15*linear α*k^2*t/α) hs fun x hx => by
    have hd := ((hasDerivAt_id' x).const_sub s).const_mul k
    refine ⟨-(k*(rad δ x^4-1)*V Q (rad δ x)*sin (k*(s-x))),?_,?_⟩
    · apply (((dVcore h Q hx.1).fun_mul hd.cos).fun_add
        ((dUcore h Q hx.1).fun_mul hd.sin)).congr_deriv
      ring
    · have hp := one_le_pow₀ (h.region hx.1).1.le (n := 4)
      rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hp))]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
        (phase_force h hi hk hx.1)
  have he : F s = V Q (rad δ s) := by simp [F]
  rw [he] at hu
  let p := k*(s-start δ)
  have hv : |F (start δ)-sin p| ≤ 2*edge α*k*t := by
    have ha := middle h hi hk (r := 2) (by norm_num)
    have hb : F (start δ)-sin p = V Q 2*cos p+(U Q 2-1)*sin p := by
      rw [show F (start δ) = V Q (rad δ (start δ))*cos p + U Q (rad δ (start δ))*sin p
        from rfl,at_start h.charge.1]
      ring
    rw [hb]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [ha.1,ha.2,mul_le_of_le_one_right (abs_nonneg (V Q 2)) (abs_cos_le_one p),
      mul_le_of_le_one_right (abs_nonneg (U Q 2-1)) (abs_sin_le_one p)]
  have hx : |sin p-sin (k*s)| ≤ k*(t/α) := by
    have hz : p ≤ k*s := mul_le_mul_of_nonneg_left (sub_le_self _ h.start_pos.le) hk.le
    rw [abs_sub_comm]
    have hl := varying (F := sin) (C := 1) hz fun x _ => ⟨_,hasDerivAt_sin x,abs_cos_le_one x⟩
    unfold p at hl ⊢
    linarith only [hl,mul_le_mul_of_nonneg_left h.start_mem.2 hk.le]
  have hi' := abs_sub_le (V Q (rad δ s)) (F (start δ)) (sin (k*s))
  have hj := abs_sub_le (F (start δ)) (sin p) (sin (k*s))
  have ha := h.positive
  have ht := h.time
  have hp := h.start_pos
  have hc : 0 ≤ linear α := by unfold linear edge; positivity
  have hh : 0 ≤ 15*linear α*k^2*t/α*start δ := by positivity
  simp only [div_eq_mul_inv] at hx hu hh ⊢
  linarith only [hi',hj,hx,hv,hu,hh]

end HawkingRadiation.ReferenceWave
