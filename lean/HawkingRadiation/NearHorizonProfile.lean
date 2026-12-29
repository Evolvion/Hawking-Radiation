import HawkingRadiation.FreedomCoreQuad

/-! # Smooth resolution of a rational jump near the horizon

The core has lapse a and inner horizon q. Write H = r f and W = r² Q.
The limit as the layer thickness goes to zero is a lapse jump at R.
Along that jump A² H is constant and d(A W)/dA = R² − 5 R H.
The smooth approximation uses this exact charge curve and integrates
the mass equation once. The tangential pressure follows from the
radial conservation equation.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.NearHorizon

def R : ℝ := 10001/10000
def a : ℝ := 10/11
def q : ℝ := 1/100
def τ : ℝ := 9/10
def H₀ := (R-1)*(1-q/R)
def C := a^2 * H₀
def ν := R^2 + (q-R^2)*a - 5*R*H₀*a*(1-a)
def μ := R + ν/R - C

theorem R_gt : 1 < R := by norm_num [R]
theorem R_pos : 0 < R := zero_lt_one.trans R_gt
theorem a_pos : 0 < a := by norm_num [a]
theorem C_pos : 0 < C := by norm_num [C,H₀,R,a,q]
theorem ν_rational : ν = 1209724961 / 12100000000 := by norm_num [ν,H₀,R,a,q]
theorem μ_rational : μ = 6655577491 / 6050605000 := by norm_num [μ,ν,C,H₀,R,a,q]
theorem parameters : ν ∈ Icc (9/100 : ℝ) (11/100) ∧ μ ∈ Icc (109/100:ℝ) (11/10) := by
  norm_num [μ,ν,C,H₀,R,a,q]

/-- Effective charge along the lapse jump. -/
def charge (b : ℝ) :=
  (a*q + (b-a)*R^2 + 5*R*C*(1/b-1/a))/b

theorem charge_left : charge a = q := by norm_num [charge,a]
theorem charge_right : charge 1 = ν := by norm_num [charge,C,ν,H₀,R,a,q]

theorem charge_range {b : ℝ} (hb : b ∈ Icc a 1) :
    charge b ∈ Icc (0:ℝ) (1/8) := by
  have hp := a_pos.trans_le hb.1
  have hh : 1 ≤ 1/b := (le_div_iff₀ hp).mpr (by simpa using hb.2)
  have hl : 1/b ≤ 1/a := one_div_le_one_div_of_le a_pos hb.1
  rw [charge,mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  have h₀ := hb.1
  have h₁ := hb.2
  norm_num only [C,H₀,R,a,q] at h₀ hl ⊢
  constructor <;> linarith only [hh,hl,h₀,h₁]

def A (ε r : ℝ) := a + (1-a)*smoothTransition ((r-R)/ε)
def W (ε r : ℝ) := charge (A ε r)
def u (ε r : ℝ) := deriv (A ε) r / A ε r
def source (ε r : ℝ) := (A ε r)^2 * (1-W ε r/r^2)
def K (ε : ℝ) := Freedom.Inner.quad (source ε)
def H (ε r : ℝ) := K ε r / (A ε r)^2
def N (ε r : ℝ) := 5*r*H ε r - 5*R*C/(A ε r)^2 + R^2-r^2

def f (ε r : ℝ) := H ε r/r
def Q (ε r : ℝ) := W ε r/r^2
def P (ε r : ℝ) := -Q ε r/2
def E (ε r : ℝ) := Q ε r/2 + H ε r * u ε r
def S (ε r : ℝ) := E ε r - N ε r * u ε r/(4*r)

variable {ε r : ℝ}

theorem A_range (ε r : ℝ) : A ε r ∈ Icc a 1 := by
  rw [A,mem_Icc]
  have hn : 0 ≤ 1-a := by norm_num [a]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hn (smoothTransition.nonneg _))
  linarith only [mul_le_of_le_one_right hn (smoothTransition.le_one ((r-R)/ε))]

theorem A_pos (ε r : ℝ) : 0 < A ε r := a_pos.trans_le (A_range ε r).1

theorem W_range (ε r : ℝ) : W ε r ∈ Icc (0:ℝ) (1/8) :=
  charge_range (A_range ε r)

theorem A_core (hε : 0 < ε) (hr : r ≤ R) : A ε r = a := by
  rw [A,smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hr) hε.le),mul_zero,add_zero]

theorem A_tail (hε : 0 < ε) (hr : R+ε ≤ r) : A ε r = 1 := by
  have hh : 1 ≤ (r-R)/ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [A,smoothTransition.one_of_one_le hh]
  ring

theorem u_core (hε : 0 < ε) (hr : r < R) : u ε r = 0 := by
  have hh : A ε =ᶠ[𝓝 r] fun _ => a := by
    filter_upwards [gt_mem_nhds hr] with x hx using A_core hε hx.le
  rw [u,hh.deriv_eq,deriv_const',zero_div]

theorem u_tail (hε : 0 < ε) (hr : R+ε < r) : u ε r = 0 := by
  have hh : A ε =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hr] with x hx using A_tail hε hx.le
  rw [u,hh.deriv_eq,deriv_const',zero_div]

theorem u_nonneg (hε : 0 < ε) (r : ℝ) : 0 ≤ u ε r := by
  have hm : Monotone (A ε) := by
    intro x y h
    have hn : 0 ≤ 1-a := by norm_num [a]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (smoothTransition.monotone
      (div_le_div_of_nonneg_right (show x-R ≤ y-R from by linarith) hε.le)) hn) a
  exact div_nonneg hm.deriv_nonneg (A_pos ε r).le

theorem source_range (ε : ℝ) (hr : 1 ≤ r) : source ε r ∈ Icc (7/10:ℝ) 1 := by
  have hu := W_range ε r
  have hp := zero_lt_one.trans_le hr
  have hh : W ε r/r^2 ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith only [hu.2,one_le_pow₀ hr (n:=2)])
  have hlo : (7/8:ℝ) ≤ 1-W ε r/r^2 := by linarith
  have ha := A_range ε r
  refine ⟨le_trans ?_ (mul_le_mul (pow_le_pow_left₀ a_pos.le ha.1 2)
    hlo (by norm_num) (sq_nonneg _)),?_⟩
  · norm_num [a]
  exact (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _
    (div_nonneg hu.1 (sq_nonneg r)))).trans (pow_le_one₀ (A_pos ε r).le ha.2)

end HawkingRadiation.NearHorizon
