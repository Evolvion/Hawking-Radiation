import HawkingRadiation.ChargedGap

/-! # Quadratic logarithm in the charged wall density -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

def drift (τ k : ℝ) := (11/3*mass τ^2-8/3*charge τ)*k^2

def localC (k : ℝ) := 122*k^2+12*Outer.force k
def poleC (k : ℝ) := 62*k^2+16*localC k
def nearC (k : ℝ) := 3*(145*k^2*144)+poleC k
def boundedC (k : ℝ) := 36*Outer.bounded k+24*k^3
def farC (k : ℝ) := 2*(12*(144*k+16))+50
def rem (t k r : ℝ) := nearC k*(t/r)*√(t/r)+boundedC k*t

variable {e : Exterior} {t τ k D N r : ℝ} {w : Probe e t k D N}
  {v : Wave (schwarzschild (t*mass τ)) k (Ioi (t*mass τ))}

namespace Cut
variable (h : Cut w τ)
include h

theorem bracket_gap (hr : t*12 ≤ r) : |8-bracket τ (t/r)| ≤ 31*(t/r) := by
  have hx := h.ratio hr
  have hu := mul_le_mul_of_nonneg_right h.M.2 hx.1
  have hl := mul_nonneg (zero_le_one.trans h.M.1) hx.1
  have hv := mul_le_of_le_one_left (sq_nonneg (t/r)) h.q.2
  have hw := mul_le_mul_of_nonneg_right hx.2 hx.1
  have hh := mul_nonneg h.q.1 (sq_nonneg (t/r))
  rw [bracket,abs_le]
  constructor <;> linarith only [hu,hl,hv,hw,hh,hx.1]

theorem coeff_gap (hr : t*12 ≤ r) :
    |coeff τ (t/r)-3*mass τ| ≤ 25*(t/r) := by
  have hx := h.ratio hr
  have hb := h.bracket_mem hr
  have hv := mul_le_mul (mul_le_of_le_one_left hx.1 h.q.2) hb.2 hb.1 hx.1
  have hu := mul_nonneg (mul_nonneg h.q.1 hx.1) hb.1
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans h.M.1) h.M.2 2) hx.1
  rw [coeff,abs_le]
  constructor <;> linarith only [hv,hu,hh,hx.1,mul_nonneg (sq_nonneg (mass τ)) hx.1]

theorem field_local (hv : Outer.Cut v (t*12)) (hr : t*12 ≤ r) (hr' : r ≤ 1) :
    |v.u r-sinc (k*r)| ≤ localC k*t*r := by
  have ht := h.time
  have hk := h.freq
  have ha := ht.trans h.wall
  have hp := ha.trans_le hr
  have hf : 0 ≤ Outer.force k := by unfold Outer.force; positivity
  have hl : 3+10*log (r/(t*12)) ≤ 10*(r/(t*12)) := by
    linarith [log_le_sub_one_of_pos (div_pos hp ha)]
  have he := mul_le_mul_of_nonneg_left hl (show 0 ≤ k^2*(t*12)^2 by positivity)
  rw [show k^2*(t*12)^2*(10*(r/(t*12))) = 120*k^2*t*r by field_simp; ring] at he
  have hm := mul_le_mul_of_nonneg_left h.M.2 (show 0 ≤ k^2*t*r by positivity)
  have hc := mul_le_mul_of_nonneg_left (show r^2 ≤ r by nlinarith)
    (show 0 ≤ t*Outer.force k by positivity)
  have hu := hv.local_variation hr hr'
  unfold localC
  unfold Outer.mismatch at hu
  rw [abs_le] at hu ⊢
  constructor <;> linarith only [hu,he,hm,hc,show 0 ≤ k^2*t*mass τ*r from
    mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans h.M.1)) hp.le,
    show 0 ≤ k^2*t*r by positivity]

theorem pole_gap (hv : Outer.Cut v (t*12)) (hr : t*12 ≤ r) (hr' : r ≤ 1) :
    |charge τ*(t/r)*(8*k^2/3 - bracket τ (t/r)*((1-v.u r^2)/r^2))| ≤
      poleC k*(t/r)^2+24*k^3*t := by
  have ht := h.time
  have hk := h.freq
  have hp := ht.trans (h.wall.trans_le hr)
  have hu := (hv.wall.component_bounds (Schwarzschild.speed hv.mass) hv.inside hr).1
  have he : |(1-v.u r^2)/r^2| ≤ 2*k^2 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp),
      show 1-v.u r^2=(1+v.u r)*(1-v.u r) by ring,abs_mul,abs_sub_comm]
    exact (mul_le_mul ((abs_add_le ..).trans (by linarith [abs_one (α := ℝ)]))
      (hv.field hr) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hf : |(1-v.u r^2)/r^2-k^2/3| ≤ 2*localC k*(t/r)+3*k^3*r := by
    have hh : |v.u r^2-sinc (k*r)^2| ≤ 2*(localC k*t*r) := by
      rw [sq_sub_sq,abs_mul]
      exact mul_le_mul ((abs_add_le ..).trans (by linarith [abs_sinc_le_one (k*r)]))
        (h.field_local hv hr hr') (abs_nonneg _) (by norm_num)
    have hv' := Outer.sinc_local (mul_pos hk hp)
    rw [show (1-v.u r^2)/r^2-k^2/3 =
      ((1-sinc (k*r)^2-(k*r)^2/3)-(v.u r^2-sinc (k*r)^2))/r^2 by field_simp; ring,
      abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp)]
    exact (abs_sub ..).trans ((add_le_add hv'.2 hh).trans_eq (by field_simp; ring))
  have hg : |8*k^2/3-bracket τ (t/r)*((1-v.u r^2)/r^2)| ≤
      31*(t/r)*(2*k^2)+8*(2*localC k*(t/r)+3*k^3*r) := by
    rw [show 8*k^2/3-bracket τ (t/r)*((1-v.u r^2)/r^2) =
      (8-bracket τ (t/r))*((1-v.u r^2)/r^2)-8*((1-v.u r^2)/r^2-k^2/3) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
    exact add_le_add (mul_le_mul (h.bracket_gap hr) he (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hf (by norm_num))
  have hx := (h.ratio hr).1
  rw [abs_mul,abs_of_nonneg (mul_nonneg h.q.1 hx)]
  exact (mul_le_mul (mul_le_of_le_one_left hx h.q.2) hg (abs_nonneg _) hx).trans_eq
    (by unfold poleC; field_simp; ring)

theorem difference (hv : Outer.Cut v (t*12)) (hr : t*12 ≤ r) :
    |coeff τ (t/r)*(v.u r^2-w.w.u r^2)/r^2| ≤ Outer.rem k (t*12) r := by
  have ht := h.time
  have hk := h.freq
  have ha := ht.trans h.wall
  have hp := ha.trans_le hr
  have hu := (hv.wall.component_bounds (Schwarzschild.speed hv.mass) hv.inside hr).1
  have hv' := (w.reflect.component_bounds (thermal_speed _ ht) h.wall hr).1
  have hh : |v.u r^2-w.w.u r^2| ≤ 2*(16*k^2*t^2*(1+log (r/(t*12)))) := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm]
    exact mul_le_mul ((abs_add_le ..).trans (by linarith)) (h.field_gap hv hr)
      (abs_nonneg _) (by norm_num)
  have hc := h.coeff_mem hr
  have hf : 0 ≤ Outer.bounded k := by unfold Outer.bounded Outer.force; positivity
  rw [abs_div,abs_of_pos (sq_pos_of_pos hp),abs_mul,abs_of_nonneg hc.1]
  refine (div_le_div_of_nonneg_right (mul_le_mul hc.2 hh (abs_nonneg _) (by norm_num))
    (sq_nonneg _)).trans (le_add_of_le_of_nonneg ?_ (mul_nonneg ha.le hf))
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hl := log_nonneg ((one_le_div ha).mpr hr)
  linarith only [show 0 ≤ k^2*t^2 by positivity, show 0 ≤ k^2*t^2*log (r/(t*12)) by positivity]

theorem near_wall (hr : t*12 ≤ r) (hr' : r ≤ 1) :
    |cost τ w r - mass τ*ReferenceWave.Outer.flat k r - drift τ k*(t/r)| ≤ rem t k r := by
  obtain ⟨v,hv⟩ := h.companion h.freq
  have ht := h.time
  have hk := h.freq
  have hp := ht.trans (h.wall.trans_le hr)
  have he : cost τ w r - mass τ*ReferenceWave.Outer.flat k r - drift τ k*(t/r) =
      mass τ*(Schwarzschild.weight v r-ReferenceWave.Outer.flat k r-Outer.drift k (t*mass τ)/r) +
      coeff τ (t/r)*(v.u r^2-w.w.u r^2)/r^2 +
      charge τ*(t/r)*(8*k^2/3 - bracket τ (t/r)*((1-v.u r^2)/r^2)) := by
    unfold cost coeff Schwarzschild.weight drift Outer.drift
    ring
  have hu := mul_le_mul h.M.2 (hv.near hr hr') (abs_nonneg _) (by norm_num)
  rw [he]
  apply (abs_add_le ..).trans
  have hs : |mass τ*(Schwarzschild.weight v r-ReferenceWave.Outer.flat k r-Outer.drift k (t*mass τ)/r)| ≤
      2*Outer.rem k (t*12) r := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans h.M.1)]
    exact hu
  apply (add_le_add ((abs_add_le ..).trans (add_le_add hs (h.difference hv hr)))
    (h.pole_gap hv hr hr')).trans
  · have hh := Outer.majorize ht hr k
    have hx := h.ratio hr
    have hf : t/r ≤ √(t/r) := by
      have hs := sq_sqrt hx.1
      nlinarith only [hs,hx.1,hx.2,sqrt_nonneg (t/r)]
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hx.1)
      (show 0 ≤ poleC k by unfold poleC localC Outer.force; positivity)
    unfold rem nearC boundedC
    linarith only [hh,hb]

theorem far_wall (ha : t*12 ≤ 1) (hr : 1 ≤ r) :
    |cost τ w r-mass τ*ReferenceWave.Outer.flat k r| ≤ farC k*t/r^2 := by
  have ht := h.time
  have hk := h.freq
  have hp := zero_lt_one.trans_le hr
  have hr' := ha.trans hr
  have hu := (w.reflect.component_bounds (thermal_speed _ ht) h.wall hr').1
  have hh := w.reflect.flat_error (thermal_speed _ ht) hk h.wall hr' h.mass_pos.le
    (fun _ hx => (by norm_num : (1:ℝ)/4 ≤ 1/2).trans (h.half hx.1))
    (fun x hx => by
      have hp' := ht.trans (h.wall.trans_le hx.1)
      rw [h.speed_eq]
      have hq := h.q.1
      field_simp
      linarith only [show 0 ≤ t*charge τ by positivity,show 0 ≤ t^2*charge τ by positivity])
  have he : |sinc (k*r)^2-w.w.u r^2| ≤ 2*((48*k+24)*t) := by
    rw [sq_sub_sq,abs_mul,abs_sub_comm]
    refine mul_le_mul ((abs_add_le ..).trans (by linarith [abs_sinc_le_one (k*r)]))
      (hh.trans ?_) (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h.M.2 (show 0 ≤ k*t by positivity),
      div_le_self (show 0 ≤ 2*(t*12) by positivity) hr]
  have hc := (h.coeff_gap hr').trans
    (mul_le_mul_of_nonneg_left (div_le_self ht.le hr) (by norm_num))
  have hs : |1-w.w.u r^2| ≤ 1 := by
    have hu' := (h.squared hr').1
    rw [abs_of_nonneg hu'.1]
    exact hu'.2
  rw [show cost τ w r-mass τ*ReferenceWave.Outer.flat k r =
    ((coeff τ (t/r)-3*mass τ)*(1-w.w.u r^2)+3*mass τ*(sinc (k*r)^2-w.w.u r^2))/r^2
      by unfold cost ReferenceWave.Outer.flat; ring,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [h.M.1] : 0 ≤ 3*mass τ)]
  refine (add_le_add (mul_le_mul hc hs (abs_nonneg _) (by positivity))
    (mul_le_mul (by linarith [h.M.2] : 3*mass τ ≤ 6) he (abs_nonneg _) (by norm_num))).trans ?_
  unfold farC
  linarith only [ht,mul_pos ht hk]

end Cut
end HawkingRadiation.Charged
