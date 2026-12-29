import HawkingRadiation.Endpoint
import HawkingRadiation.Saturation
import HawkingRadiation.FlightAverage
import HawkingRadiation.FlightMatch

/-! # The fixed inner radius and a shrinking optical window

The supporting inequality already fixes the lapse at 1.01. To reach
1+t we will use a frequency window spanning the radial interval from
1+t/2 to 1+t. Its optical depth is bounded below uniformly.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A μ : ℝ}

namespace Comparison

variable (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem fixed_lapse (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => (e n).A (101/100)) atTop (𝓝 AStar) := by
  obtain ⟨hm,ha⟩ := c.equality (Eventually.of_forall fun _ => le_rfl) he
  subst μ A
  have ha := c.scales.orbit.lapse
  have hr := c.scales.orbit.radius
  let β := fun n => (e n).allowance (d n) / (e n).A (d n)
  have ht := c.scales.temperature
  have hb : Tendsto β atTop (𝓝 0) := by
    have hu := hr.sub_const 1
    have hh := ht.add ((hu.const_mul 4).mul (ht.add (hu.const_mul 7)))
    simpa [β,Exterior.allowance,Pi.div_def] using hh.div ha AStar_pos.ne'
  have hu := ((c.model.limit.log muStar_pos.ne').add (hb.div_const 2)).add
    ((hb.pow 2).div_const 2)
  simp only [zero_div, add_zero,zero_pow (by decide : 2 ≠ 0)] at hu
  have hd := hr.eventually_lt_const (show (1:ℝ) < 101/100 by norm_num)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    filter_upwards [hd, ha.eventually_const_lt hy] with n hn hn'
    exact hn'.trans_le ((e n).lapse_mono (c.scales.orbit.d_gt n).le
      ((c.scales.orbit.d_gt n).le.trans hn.le) hn.le)
  · intro y hy
    have hl : 0 < lStar := by linarith [lStar_mem.1]
    have hy' := mul_lt_mul_of_pos_left (log_lt_log AStar_pos hy) hl
    have hc : log muStar < log 2 + lStar * log y - Support.K lStar (1/4) := by
      have hh : slack lStar muStar AStar = 0 := candidate_contact lStar
      unfold slack at hh
      linarith only [hh,hy']
    filter_upwards [hd,hu.eventually_lt_const hc,
      c.scales.large.eventually (eventually_ge_atTop 60)] with n hn hn' hρ
    by_contra! h
    have hg := (e n).endpoint_slack lStar_mem (c.scales.orbit.d_gt n) hn.le hρ
    have hh := mul_le_mul_of_nonneg_left (log_le_log (AStar_pos.trans hy) h) hl.le
    unfold slack at hg
    unfold β at hn'
    linarith only [hg,hn',hh]

end Comparison

namespace Throat

open Transfer

/-- An optical duration of at least 1/1000 remains at 1+t. -/
theorem flight_min {e : Exterior} {t d : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hτ : e.τ = 4*π*t) (hd : 1+2*t ≤ d) :
    1/1000 ≤ e.flight t d (1+t) := by
  have hx : 1 < 1+t := by linarith
  have hy : 1+t < 1+2*t := by linarith
  have hd' := (hx.trans hy).trans_le hd
  have hu (r : ℝ) (hr : r ∈ Ioo (1+t) (1+2*t)) : e.g r ≤ 1000*t^2 := by
    have hr' := hx.trans hr.1
    have h₀ : e.allowance r ≤ 256*t := by
      have hh : e.τ + 7*(r-1) ≤ 30*t := by
        rw [hτ]
        linarith only [mul_le_mul_of_nonneg_right pi_le_four ht.le,hr.2]
      have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(r-1) by linarith)
      unfold Exterior.allowance
      rw [hτ] at h₁ ⊢
      linarith only [h₁,mul_le_mul_of_nonneg_right pi_le_four ht.le,
        mul_le_mul_of_nonneg_right (show r-1 ≤ 2 by linarith [hr.2]) ht.le]
    have h₁ := e.Dcore_upper hr'.le
    have h₂ : e.g r ≤ e.allowance r*(r-1) + e.A r*(r-1)^2 := by
      apply le_of_mul_le_mul_left _ (e.A_pos hr'.le)
      have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hr'.le (n := 2))
        (e.potential_nonneg hr'.le)
      unfold Exterior.Dcore Exterior.potential at h₁ hh
      linarith only [h₁,hh]
    have h₃ := mul_le_mul h₀ (show r-1 ≤ 2*t by linarith [hr.2])
      (sub_nonneg.mpr hr'.le) (by positivity)
    have h₄ := mul_le_of_le_one_left (sq_nonneg (r-1)) (e.lapse_le_one hr'.le)
    have h₅ := pow_le_pow_left₀ (sub_nonneg.mpr hr'.le) (show r-1 ≤ 2*t by linarith [hr.2]) 2
    linarith only [h₂,h₃,h₄,h₅,sq_nonneg t]
  obtain ⟨r,hr,_,h⟩ := e.flight_mean ht hx hy hd
  rw [div_le_div_iff₀ (e.speed_bounds (hx.trans hr.1)).1 (sub_pos.mpr hy)] at h
  have hh := mul_le_mul_of_nonneg_left (hu r hr)
    (e.flight_nonneg ht hx (hy.le.trans hd))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  linarith only [hh,h]

theorem Match.window_inside (h : Match e t d R A) :
    ∀ᶠ n in atTop, 1 + 2*t n ≤ d n := by
  filter_upwards [h.speed.eventually (eventually_ge_atTop 2)] with n hn
  have ht := (h.orbit n 0 le_rfl).positive
  have hd := h.d_gt n
  have hg := (e n).speed_bounds hd
  have hm : 2-d n ≤ 1/(d n) := by
    rw [le_div_iff₀ (zero_lt_one.trans hd)]
    linarith [sq_nonneg (d n-1)]
  linarith only [hg.2.1,hg.2.2,hm,(le_div_iff₀ ht).mp hn]

section Single

variable (e : Exterior) {t d : ℝ}

def gap (t d : ℝ) := max ((e.A d) - (e.A (1+t))) 0

def penalty (t d k : ℝ) := (gap e t d / t) * window e t d (1+t/2) (1+t) k

theorem gap_mem (ht : 0 < t) (hd : 1 < d) : gap e t d ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (by linarith [e.lapse_le_one hd.le,e.A_pos (show 1 ≤ 1+t by linarith)]) zero_le_one⟩

theorem penalty_mem (ht : 0 < t) (hd : 1 < d) (k : ℝ) :
    penalty e t d k ∈ Icc (0:ℝ) 1 := by
  have hw := window_bounds e t k (show 1 < 1+t/2 by linarith) (show 1+t/2 ≤ 1+t by linarith) hd
  have hg := gap_mem e ht hd
  unfold penalty
  refine ⟨mul_nonneg (div_nonneg hg.1 ht.le) hw.1,?_⟩
  rw [div_mul_eq_mul_div,div_le_one ht]
  exact (mul_le_of_le_one_left hw.1 hg.2).trans (by linarith [hw.2])

theorem penalty_integrable (ht : 0 < t) (hd : 1 < d) :
    IntegrableOn (fun k => penalty e t d k * weight k) (Ioi 0) := by
  unfold penalty
  simp_rw [mul_assoc]
  exact (window_integrable e t (show 1 < 1+t/2 by linarith)
    (show 1+t/2 ≤ 1+t by linarith) hd).integrable.const_mul _

theorem penalty_lower (ht : 0 < t) (ht' : t ≤ 1)
    (hτ : e.τ = 4*π*t) (hd : 1+2*t ≤ d) :
    (bandWeight / 72000000) * gap e t d ≤ ∫ k in Ioi 0, penalty e t d k * weight k := by
  have hm := flight_min ht ht' hτ hd
  have hx : 1 < 1+t/2 := by linarith
  have hy : 1+t/2 ≤ 1+t := by linarith
  have hd' : 1+t ≤ d := by linarith
  have hu := window_lower (e := e) ht hx hy hd'
  have hv : 1/1000000 ≤ min 1 (e.flight t d (1+t) ^ 2) :=
    le_min (by norm_num) (by nlinarith only [hm])
  have hh := mul_le_mul_of_nonneg_left hv
    (mul_nonneg bandWeight_pos.le (div_nonneg (sub_nonneg.mpr hy) (by norm_num : (0:ℝ) ≤ 36)))
  unfold penalty
  simp_rw [mul_assoc,integral_const_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hh.trans hu)
    (div_nonneg (gap_mem e ht (hx.trans_le (hy.trans hd'))).1 ht.le))
  field_simp
  ring

end Single
end Throat

end HawkingRadiation
