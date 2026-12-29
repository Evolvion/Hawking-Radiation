import HawkingRadiation.NearHorizonMatching

/-! # Integrable control of the optical change to the right of the jump -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.NearHorizon

open Transfer HawkingRadiation.Uniform Response

def width (n : ℕ) := 1/((n:ℝ)+1)
theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
theorem width_limit : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def family (n : ℕ) := exterior (width_pos n)
def outsideMass (n : ℕ) := mass (width n)

theorem mass_tendsto : Tendsto outsideMass atTop (𝓝 μ) :=
  mass_limit.comp (tendsto_nhdsWithin_iff.mpr ⟨width_limit,.of_forall width_pos⟩)

theorem family_smooth (n : ℕ) : Layer.Smooth (family n) := smooth (width_pos n)
theorem family_temp (n : ℕ) : (family n).τ = τ := temperature (width_pos n)

theorem family_core (n : ℕ) {r : ℝ} (hr : r ∈ Icc (1:ℝ) R) :
    (family n).f r = (1-1/r)*(1-q/r) ∧ (family n).A r = a ∧
    (family n).Q r = q/r^2 := core (width_pos n) hr

theorem family_tail (n : ℕ) {r : ℝ} (hr : R+width n ≤ r) :
    (family n).f r = tailSpeed (outsideMass n) r ∧ (family n).A r = 1 ∧
    (family n).Q r = ν/r^2 := tail (width_pos n) hr

def optical (n : ℕ) (x : ℝ) := 1/speed (family n) x - 1/outer x
def floor : ℝ := 1/1000000
def bound := 5*t / floor^2

theorem floor_pos : 0 < floor := by norm_num [floor]
theorem bound_pos : 0 < bound := div_pos (mul_pos (by norm_num) t_pos) (sq_pos_of_pos floor_pos)

variable {n : ℕ} {x : ℝ}

theorem scaled_right (hx : wall < x) : R < x/t :=
  (lt_div_iff₀ t_pos).mpr (by rw [mul_comm]; exact hx)

theorem model_tail (hx : wall < x) : outer x = tailSpeed μ (x/t) :=
  continuation_eq (scaled_right hx).le

theorem speed_tail (hn : R+width n ≤ x/t) :
    speed (family n) x = tailSpeed (outsideMass n) (x/t) := by
  obtain ⟨hf,ha,_⟩ := family_tail n hn
  rw [speed,thermal,Exterior.g,ha,one_mul,hf]

theorem floor_speed (n : ℕ) (hx : wall < x) : floor ≤ speed (family n) x := by
  have hh := scaled_right hx
  refine le_trans ?_ (metric_lower (width_pos n) (R_gt.trans hh))
  rw [le_div_iff₀ (R_pos.trans hh)]
  rw [R] at hh
  unfold floor
  linarith

theorem floor_outer (hx : wall < x) : floor ≤ outer x :=
  (continuation_bounds (R_gt.trans (scaled_right hx)).le).1

theorem change_bound (hm : |outsideMass n-μ| ≤ 5) (hx : wall < x) :
    |outer x-speed (family n) x| ≤ 5*t/x := by
  have hp := wall_pos.trans hx
  have ht := t_pos
  rcases le_or_gt (R+width n) (x/t) with h|h
  · rw [model_tail hx,speed_tail h,
      show tailSpeed μ (x/t)-tailSpeed (outsideMass n) (x/t) = (outsideMass n-μ)*t/x by
        unfold tailSpeed
        field_simp
        ring,
      abs_div,abs_mul,abs_of_pos hp,abs_of_pos ht]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm ht.le) hp.le
  · have hi := wall_gt.trans hx
    have hu := (modes (family n)).speed
    have hb : |outer x-speed (family n) x| ≤ 1 := abs_le.mpr
      ⟨by linarith [hu.le hi,outer_speed.pos hi],by linarith [outer_speed.le hi,hu.pos hi]⟩
    have hw : width n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    have hc : x/t < 5 := by rw [R] at h; linarith
    exact hb.trans ((le_div_iff₀ hp).mpr (by simpa only [one_mul] using ((div_lt_iff₀ ht).mp hc).le))

theorem optical_bound (hm : |outsideMass n-μ| ≤ 5) (hx : wall < x) :
    |optical n x| ≤ bound/x := by
  have ha := floor_speed n hx
  have hb := floor_outer hx
  have hp := floor_pos.trans_le ha
  have hq := floor_pos.trans_le hb
  have hd : floor^2 ≤ speed (family n) x * outer x := by
    rw [sq]
    exact mul_le_mul ha hb floor_pos.le hp.le
  rw [optical,one_div,one_div,inv_sub_inv hp.ne' hq.ne',abs_div,abs_of_pos (mul_pos hp hq)]
  refine (div_le_div₀ ((abs_nonneg _).trans (change_bound hm hx)) (change_bound hm hx)
    (sq_pos_of_pos floor_pos) hd).trans_eq ?_
  unfold bound
  ring

theorem optical_tendsto (hx : wall < x) : Tendsto (fun n => optical n x) atTop (𝓝 0) := by
  have hm := (((mass_tendsto.div_const (x/t)).const_sub 1).add_const (ν/(x/t)^2))
  have hs : Tendsto (fun n => speed (family n) x) atTop (𝓝 (outer x)) := by
    rw [model_tail hx]
    apply hm.congr'
    filter_upwards [width_limit.eventually_lt_const (sub_pos.mpr (scaled_right hx))] with i hi
    exact (speed_tail (n:=i) (x:=x) (by linarith)).symm
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).div hs (outer_speed.pos (wall_gt.trans hx)).ne'
  simpa only [optical,sub_self] using! hh.sub_const (1/outer x)

end HawkingRadiation.NearHorizon
