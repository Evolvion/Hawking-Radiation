import HawkingRadiation.ChargedEnergy

/-! # Charge perturbation of a reflecting wave -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

/- Subtract the excess integrated flux before taking the difference
energy. Dividing by 1 + log(r/a) then controls the charge perturbation
by O(t² log(r/a)) uniformly from the shrinking wall. -/
open Far

namespace Cut

variable {e : Exterior} {t τ k D N r : ℝ} {w : Probe e t k D N}
  {v : Wave (schwarzschild (t*mass τ)) k (Ioi (t*mass τ))}
  (h : Cut w τ) (hv : Outer.Cut v (t*12))
include h hv

theorem reciprocal (hr : t*12 ≤ r) :
    |1/thermal e t r-1/schwarzschild (t*mass τ) r| ≤ 4*t^2/r^2 := by
  have hp := h.time.trans (h.wall.trans_le hr)
  have he : |r*(thermal e t r-schwarzschild (t*mass τ) r)| ≤ t^2/r := by
    rw [h.speed_eq,schwarzschild,add_sub_cancel_left,show r*(t^2*charge τ/r^2) =
      t^2/r*charge τ by field_simp,abs_of_nonneg (mul_nonneg (by positivity) h.q.1)]
    exact mul_le_of_le_one_right (by positivity) h.q.2
  exact (reciprocal_gap hp (by norm_num : (0:ℝ) < 1/2) (h.half hr)
    (hv.floor hr) he).trans_eq (by ring)

theorem offset_gap (hr : t*12 ≤ r) : |offset (thermal e t) v (t*12) r| ≤ 4*k*t^2/r := by
  have ht := h.time
  have hk := h.freq
  have hp := ht.trans (h.wall.trans_le hr)
  have hg := Schwarzschild.speed hv.mass
  have hh := varying (F := impulse (thermal e t) v (t*12)) (C := 4*k*t^2) hr fun x hx => by
    have hu := (hv.wall.component_bounds hg hv.inside hx.1).1
    have hx' := ht.trans (h.wall.trans_le hx.1)
    refine ⟨_,dimpulse v (thermal_speed _ ht) hg h.wall hv.inside hx.1,?_⟩
    rw [forcing,abs_mul,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ k*x^2)]
    exact (mul_le_mul (mul_le_of_le_one_right (by positivity) hu) (h.reciprocal hv hx.1)
      (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  rw [show impulse (thermal e t) v (t*12) (t*12) = 0 by simp [impulse],sub_zero] at hh
  rw [offset,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
  exact hh.trans ((mul_le_mul_of_nonneg_left (sub_le_self r (show 0 ≤ t*12 by positivity))
    (by positivity : 0 ≤ 4*k*t^2)).trans_eq (by field_simp))

theorem drive_gap (hr : t*12 ≤ r) :
    |Far.drive (thermal e t) v (t*12) r| ≤ 16*k^2*t^2/r := by
  have ht := h.time
  have hk := h.freq
  have hp := ht.trans (h.wall.trans_le hr)
  have hu := velocity hv.wall (Schwarzschild.speed hv.mass) hk hv.inside hr
    (by norm_num : (0:ℝ) < 1/2) (fun _ hx => hv.floor hx.1)
  have hg := (thermal_speed e ht).pos (h.wall.trans_le hr)
  rw [Far.drive,abs_mul,abs_of_pos hk]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hk.le).trans
  rw [abs_div,abs_of_pos hg,abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div₀ (by positivity)
    (h.offset_gap hv hr) (by norm_num : (0:ℝ)<1/2) (h.half hr))
    (mul_le_mul (h.reciprocal hv hr) hu (abs_nonneg _) (by positivity))) hk.le).trans_eq ?_
  field_simp
  ring

theorem field_gap (hr : t*12 ≤ r) :
    |w.w.u r-v.u r| ≤ 16*k^2*t^2*(1+log (r/(t*12))) := by
  let G (x : ℝ) := 1+log x-log (t*12)
  let C := 16*k^2*t^2
  let F (x : ℝ) := (Far.X w.w v x^2+Far.Z w.w v (t*12) x^2)/G x-C^2*G x
  have ht := h.time
  have ha := ht.trans h.wall
  have hg (x : ℝ) (hx : t*12 ≤ x) : 0 < G x := by unfold G; linarith [log_le_log ha hx]
  have he : AntitoneOn F (Icc (t*12) r) := by
    refine anti_of_deriv (convex_Icc _ _) ?_
    intro x hx
    have hp := ha.trans_le hx.1
    have hh := hg x hx.1
    have hs := (thermal_speed e ht).pos (h.wall.trans_le hx.1)
    have hd := (((hasDerivAt_log hp.ne').const_add 1).sub_const (log (t*12)))
    have hd' := (((((dX w.w v h.wall hv.inside hx.1).fun_pow 2).fun_add
      ((dZ w.w v (thermal_speed e ht) (Schwarzschild.speed hv.mass) h.wall hv.inside hx.1).fun_pow
        2)).fun_div hd hh.ne').fun_sub (hd.const_mul (C^2)))
    let u := Far.X w.w v x
    let z := Far.Z w.w v (t*12) x
    let d := Far.drive (thermal e t) v (t*12) x
    have hf : HasDerivAt F ((2*u*d*x*G x-u^2-z^2-4*z^2*G x-C^2*G x^2)/(x*G x^2)) x := by
      apply hd'.congr_deriv
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      unfold u z d
      change ((2*Far.X w.w v x * _ + 2*Far.Z w.w v (t*12) x * _) * G x - _ * x⁻¹) /
        (G x)^2 - C^2*x⁻¹ = _
      field_simp
      ring
    refine ⟨_,hf,div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)⟩
    have hb : |d*x| ≤ C := by rw [abs_mul,abs_of_pos hp]; exact (le_div_iff₀ hp).mp (h.drive_gap hv hx.1)
    have hu := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hu
    linarith only [sq_nonneg (u-d*x*G x),sq_nonneg z,mul_nonneg (sq_nonneg z) hh.le,
      mul_le_mul_of_nonneg_right hu (sq_nonneg (G x))]
  have hh : F (t*12) ≤ 0 := by
    simp [F,Far.X,Far.Z,w.reflect.1,w.reflect.2,hv.wall.1,hv.wall.2,offset,impulse,G]
    exact sq_nonneg _
  have hf := (he (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr).trans hh
  have hp := hg _ hr
  have hm := (div_le_iff₀ hp).mp (sub_nonpos.mp hf)
  rw [log_div (ha.trans_le hr).ne' ha.ne',← add_sub_assoc]
  apply abs_le_of_sq_le_sq _ (mul_nonneg (by positivity : 0 ≤ C) hp.le)
  change Far.X w.w v r^2 ≤ (C*G r)^2
  linarith only [hm,sq_nonneg (Far.Z w.w v (t*12) r)]

end Cut
end HawkingRadiation.Charged
