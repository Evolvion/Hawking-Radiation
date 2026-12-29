import HawkingRadiation.TransitionScaleBase
import HawkingRadiation.TransitionCrossDet

/-! # Charged wave determinants at different temperatures

In horizon coordinates the singular part of the optical coefficient
is independent of temperature. Its difference is uniformly bounded,
even when the comparison radius tends to one.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

theorem charged_family : ContinuousFamily Charged.exterior (Ioc (0:ℝ) 1) := by
  refine ⟨fun _ ht => baseScale_cont ht,?_⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => Layer.RN p.1 p.2) (Ioc (0:ℝ) 1 ×ˢ Ioi 1) := by
    have hn (p : ℝ × ℝ) (hp : p ∈ Ioc (0:ℝ) 1 ×ˢ Ioi 1) : p.2 ≠ 0 :=
      (zero_lt_one.trans hp.2).ne'
    unfold Layer.RN
    fun_prop (disch := exact hn _ ‹_›)
  exact hc.congr (fun p hp => congrFun (base_metric hp.1) p.2)

namespace Scale

variable {u v k r : ℝ}

/-- The optical coefficient for the first-order wave system. -/
def density (u r : ℝ) := baseScale u / Layer.RN u r

theorem density_sub (hu : u ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) (hr : 1 < r) :
    density u r - density v r =
      (u-v)*r^2/(4*π*(r-1+u)*(r-1+v)) := by
  have hp := zero_lt_one.trans hr
  have hx := sub_pos.mpr hr
  have ha := add_pos hx hu.1
  have hb := add_pos hx hv.1
  have he (z : ℝ) : Layer.RN z r = (r-1)*(r-1+z)/r^2 := by
    unfold Layer.RN
    field_simp
    ring
  rw [density,density,baseScale_eq hu,baseScale_eq hv,he,he]
  field_simp
  ring

theorem density_bound (hu : u ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1)
    (h : v/2 ≤ u) (hr : 1 < r) :
    |density u r - density v r| ≤ |u-v|/(4*π*(v/2)*v) := by
  have hp := zero_lt_one.trans hr
  have hx := sub_pos.mpr hr
  have ha := add_pos hx hu.1
  have hb := add_pos hx hv.1
  have hv₀ := hv.1
  have h₁ : v/2*r ≤ r-1+u := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu.2) hx.le, mul_le_mul_of_nonneg_right h hp.le]
  have h₂ : v*r ≤ r-1+v := by linarith only [mul_nonneg (sub_nonneg.mpr hv.2) hx.le]
  rw [density_sub hu hv hr,abs_div,abs_mul,abs_of_nonneg (sq_nonneg r),
    abs_of_pos (by positivity : 0 < 4*π*(r-1+u)*(r-1+v))]
  calc
    _ ≤ |u-v| * r^2/(4*π*(v/2*r)*(v*r)) := by gcongr
    _ = _ := by field_simp

theorem density_eq (hu : u ∈ Ioc (0:ℝ) 1) (r : ℝ) :
    Cross.density (Charged.exterior u) r = density u r := by
  rw [Cross.density,base_metric hu]
  rfl

abbrev Wave (u k : ℝ) :=
  Solution (thermal (Charged.exterior u) (baseScale u)) k (Ioi (baseScale u))

def left (P : Wave u k) (r : ℝ) := leftWave P (baseScale u * r)
def right (P : Wave u k) (r : ℝ) := rightWave P (baseScale u * r)

theorem left_deriv (P : Wave u k) (hu : u ∈ Ioc (0:ℝ) 1) (hr : 1 < r) :
    HasDerivAt (left P)
      (right P r/r - Complex.I*k*(density u r : ℂ)*left P r) r := by
  rw [← density_eq hu]
  exact Cross.left_deriv P hr

theorem right_deriv (P : Wave u k) (hu : u ∈ Ioc (0:ℝ) 1) (hr : 1 < r) :
    HasDerivAt (right P)
      (left P r/r + Complex.I*k*(density u r : ℂ)*right P r) r := by
  rw [← density_eq hu]
  exact Cross.right_deriv P hr

def cross (P : Wave u k) (Y : Wave v k) (r : ℝ) :=
  right P r*left Y r - right Y r*left P r

def rate (P : Wave u k) (Y : Wave v k) (r : ℝ) :=
  Complex.I*k*((density u r - density v r : ℝ) : ℂ) *
    (right P r*left Y r + right Y r*left P r)

theorem cross_deriv (P : Wave u k) (Y : Wave v k) (hu : u ∈ Ioc (0:ℝ) 1)
    (hv : v ∈ Ioc (0:ℝ) 1) (hr : 1 < r) :
    HasDerivAt (cross P Y) (rate P Y r) r := by
  rw [rate,← density_eq hu,← density_eq hv]
  exact Cross.cross_deriv P Y hr

def bounded (P : Wave u k) (x B : ℝ) :=
  ‖left P x‖ ≤ B ∧ ‖right P x‖ ≤ B

theorem cross_change (P : Wave u k) (Y : Wave v k) (hu : u ∈ Ioc (0:ℝ) 1)
    (hv : v ∈ Ioc (0:ℝ) 1) (h : v/2 ≤ u) (hk : 0 < k)
    {a B : ℝ} (ha : 1 < a) (hr : 1 < r) (hb : 0 ≤ B)
    (hP : ∀ x ∈ uIcc a r, bounded P x B) (hY : ∀ x ∈ uIcc a r, bounded Y x B) :
    ‖cross P Y r - cross P Y a‖ ≤
      k*(|u-v|/(4*π*(v/2)*v))*(B*B+B*B)*‖r-a‖ := by
  have hv₀ := hv.1
  refine Cross.cross_change P Y hk ha hr hb (by positivity) ?_ hP hY
  intro x hx
  rw [density_eq hu,density_eq hv]
  exact density_bound hu hv h ((lt_min ha hr).trans_le hx.1)

/-- Only one endpoint is needed. It may move toward the horizon or infinity
as the prescribed error decreases. -/
theorem cross_zero (P : (u : ℝ) → Wave u k) (hv : v ∈ Ioc (0:ℝ) 1)
    (hk : 0 < k) (hr : 1 < r)
    (he : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 1 < a ∧ ∃ B : ℝ, 0 ≤ B ∧
       ∀ u ∈ Ioc (0:ℝ) 1, v/2 ≤ u →
         (∀ x ∈ uIcc a r, bounded (P u) x B) ∧ ‖cross (P u) (P v) a‖ < ε) :
    Tendsto (fun u => cross (P u) (P v) r) (𝓝[Ioc (0:ℝ) 1] v) (𝓝 0) := by
  refine Cross.cross_zero charged_family P hv hk hr ?_
  intro ε hε
  obtain ⟨a,ha,B,hb,hu⟩ := he ε hε
  refine ⟨a,ha,B,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (half_lt_self hv.1))] with u hu' h
  exact hu u hu' (le_of_lt h)

end Scale
end HawkingRadiation.Response
