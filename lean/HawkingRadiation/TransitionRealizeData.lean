import HawkingRadiation.TransitionControlBounds
import HawkingRadiation.FreedomCoreQuad

/-! # Annular directions and exact profiles by quadrature

The prescribed controls are nonnegative smooth directions c and d.
We impose A' = ε c. The source of Z = A r² Q uses a lower estimate
for f in the coefficient of c. This leaves a nonnegative correction
of order ε² in the second control. The radial field equation integrates
directly for N = r A² f.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response.Realize
open Freedom.Inner (quad dquad smooth_quad)

structure Direction where
  a : ℝ
  b : ℝ
  τ : ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
  M : ℝ
  start : 1 < a
  order : a < b
  temp : τ ∈ Ioo (0:ℝ) 1
  smooth_c : ContDiff ℝ ∞ c
  smooth_d : ContDiff ℝ ∞ d
  pos : ∀ s, 0 ≤ c s ∧ 0 ≤ d s
  support : ∀ s, s ∉ Icc a b → c s = 0 ∧ d s = 0
  cap_pos : 0 < M
  cap : ∀ s ∈ Icc a b, c s + d s ≤ M

namespace Direction

variable (p : Direction)

def L := (1+6*p.b^2)*p.b*p.M
def K := 32*p.L

def A (ε r : ℝ) := 1-ε*quad p.c p.b+ε*quad p.c r
def lower (ε r : ℝ) := Layer.RN p.τ r - p.K*ε

def source (ε r : ℝ) :=
  (r^2-5*r^2*p.lower ε r)*p.c r + 2*r^2*p.d r

def Z (ε r : ℝ) := p.A ε 1 - p.τ + ε*quad (p.source ε) r

def rate (ε r : ℝ) := (p.A ε r)^2 - p.A ε r*p.Z ε r/r^2
def N (ε : ℝ) := quad (p.rate ε)
def metric (ε r : ℝ) := p.N ε r / (r * (p.A ε r)^2)

def Q (ε r : ℝ) := p.Z ε r / (r^2 * p.A ε r)
def U (ε r : ℝ) := r * (ε*p.c r) / p.A ε r

def effective (ε r : ℝ) := p.d r + (5/2)*(p.metric ε r-p.lower ε r)*p.c r
def V (ε r : ℝ) := r * (ε*p.effective ε r) / p.A ε r

def E (ε r : ℝ) := p.Q ε r/2 + p.metric ε r*p.U ε r
def P (ε r : ℝ) := -(p.Q ε r)/2
def S (ε r : ℝ) := p.E ε r - p.V ε r/2

structure Small (ε : ℝ) : Prop where
  positive : 0 < ε
  thermal : p.K*ε < p.τ
  charge : p.K*ε < 1-p.τ
  stress : 6*p.b^3*p.M*ε < 1-p.τ

theorem small : ∀ᶠ ε in 𝓝[>] (0:ℝ), p.Small ε := by
  have ht (B : ℝ) : Tendsto (fun ε : ℝ => B*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul B
  have hq := sub_pos.mpr p.temp.2
  filter_upwards [self_mem_nhdsWithin,(ht p.K).eventually_lt_const p.temp.1,
    (ht p.K).eventually_lt_const hq,(ht (6*p.b^3*p.M)).eventually_lt_const hq] with ε he ht hc hs
  exact ⟨he,ht,hc,hs⟩

theorem outer : 1 < p.b := p.start.trans p.order
theorem b_pos : 0 < p.b := zero_lt_one.trans p.outer
theorem L_pos : 0 < p.L := by
  have := p.b_pos
  have := p.cap_pos
  unfold L
  positivity

theorem K_pos : 0 < p.K := mul_pos (by norm_num) p.L_pos

theorem smooth_A (ε : ℝ) : ContDiffOn ℝ ∞ (p.A ε) (Ioi 0) :=
  contDiffOn_const.add (contDiffOn_const.mul (smooth_quad p.smooth_c.contDiffOn))

theorem smooth_lower (ε : ℝ) : ContDiffOn ℝ ∞ (p.lower ε) (Ioi 0) := by
  have hn (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) := (mem_Ioi.mp hr).ne'
  unfold lower Layer.RN
  fun_prop (disch := exact hn)

theorem smooth_source (ε : ℝ) : ContDiffOn ℝ ∞ (p.source ε) (Ioi 0) := by
  have ha := p.smooth_lower ε
  have hc := p.smooth_c
  have hd := p.smooth_d
  unfold source
  fun_prop

theorem smooth_Z (ε : ℝ) : ContDiffOn ℝ ∞ (p.Z ε) (Ioi 0) :=
  contDiffOn_const.add (contDiffOn_const.mul (smooth_quad (p.smooth_source ε)))

theorem smooth_rate (ε : ℝ) : ContDiffOn ℝ ∞ (p.rate ε) (Ioi 0) :=
  ((p.smooth_A ε).pow 2).sub (((p.smooth_A ε).mul (p.smooth_Z ε)).div
    (contDiffOn_id.pow 2) (fun _ hr => (pow_pos (mem_Ioi.mp hr) 2).ne'))

theorem smooth_N (ε : ℝ) : ContDiffOn ℝ ∞ (p.N ε) (Ioi 0) := smooth_quad (p.smooth_rate ε)

variable {r ε : ℝ}

theorem dA (ε : ℝ) (hr : 0 < r) : HasDerivAt (p.A ε) (ε*p.c r) r :=
  ((dquad p.smooth_c.contDiffOn hr).const_mul ε).const_add _

theorem dZ (ε : ℝ) (hr : 0 < r) : HasDerivAt (p.Z ε) (ε*p.source ε r) r :=
  ((dquad (p.smooth_source ε) hr).const_mul ε).const_add _

theorem dN (ε : ℝ) (hr : 0 < r) : HasDerivAt (p.N ε) (p.rate ε r) r :=
  dquad (p.smooth_rate ε) hr

theorem A_left (ε : ℝ) : p.A ε 1 = 1-ε*quad p.c p.b := by simp [A,quad]
theorem Z_left (ε : ℝ) : p.Z ε 1 = p.A ε 1-p.τ := by simp [Z,quad]
theorem N_left (ε : ℝ) : p.N ε 1 = 0 := by simp [N,quad]
theorem metric_left (ε : ℝ) : p.metric ε 1 = 0 := by rw [metric,N_left,zero_div]

end Direction
end HawkingRadiation.Response.Realize
