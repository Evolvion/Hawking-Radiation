import HawkingRadiation.AngularSeries

/-! # The two angular energies

Here q = r² φ' with prime denoting the optical derivative, and p is
the optical derivative of Y = rφ. The real pair is normalized to unit
horizon amplitude. Its free energy E at infinity gives transmission
4w²/(E+2w²), by the conserved flux. -/
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

def centrifugal (e : Exterior) (r : ℝ) := e.A r*e.g r/r^2
def potential (e : Exterior) (Λ r : ℝ) :=
  e.g r * (deriv e.g r/r + e.A r*Λ/r^2)

structure Mode (e : Exterior) (Λ w : ℝ) where
  u : ℝ → ℝ
  q : ℝ → ℝ
  du : ∀ r, 1 < r → HasDerivAt u (q r/(r^2*e.g r)) r
  dq : ∀ r, 1 < r → HasDerivAt q ((e.A r*Λ-w^2*r^2/e.g r)*u r) r

variable {e : Exterior} {Λ w r L R B : ℝ}

namespace Mode

variable (X Y : Mode e Λ w)

def v (r : ℝ) := X.q r/r^2
def y (r : ℝ) := r*X.u r
def p (r : ℝ) := e.g r*X.u r + X.q r/r
def left (r : ℝ) := X.v r^2+w^2*X.u r^2
def right (r : ℝ) := X.p r^2+w^2*X.y r^2
def flux (r : ℝ) := X.u r*Y.q r-X.q r*Y.u r

def mix (c d : ℝ) : Mode e Λ w where
  u r := c*X.u r+d*Y.u r
  q r := c*X.q r+d*Y.q r
  du r hr := (((X.du r hr).const_mul c).add ((Y.du r hr).const_mul d)).congr_deriv (by ring)
  dq r hr := (((X.dq r hr).const_mul c).add ((Y.dq r hr).const_mul d)).congr_deriv (by ring)

lemma p_mix (c d : ℝ) (r : ℝ) : (X.mix Y c d).p r = c*X.p r+d*Y.p r := by
  simp only [p,mix]
  ring

lemma flux_eq (hL : 1 < L) (hr : 1 < r) : X.flux Y r = X.flux Y L := by
  refine Transfer.constant_of_deriv (convex_Ioi 1) ?_ hr hL
  intro t ht
  refine (((X.du t ht).mul (Y.dq t ht)).sub
    ((X.dq t ht).mul (Y.du t ht))).congr_deriv ?_
  ring

lemma flux_p (hr : 1 < r) : X.y r*Y.p r-X.p r*Y.y r = X.flux Y r := by
  have hp : 0 < r := zero_lt_one.trans hr
  unfold y p flux
  field_simp
  ring

lemma dv (hr : 1 < r) :
    HasDerivAt X.v (((centrifugal e r*Λ-w^2)/e.g r)*X.u r-2*X.v r/r) r := by
  have hp : 0 < r := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  refine ((X.dq r hr).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (pow_pos hp _).ne').congr_deriv ?_
  simp only [v,centrifugal,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

lemma dy (hr : 1 < r) : HasDerivAt X.y (X.p r/e.g r) r := by
  have hp : 0 < r := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  refine ((hasDerivAt_id' r).fun_mul (X.du r hr)).congr_deriv ?_
  unfold p
  field_simp

lemma dp (hr : 1 < r) :
    HasDerivAt X.p ((potential e Λ r-w^2)/e.g r*X.y r) r := by
  have hp : 0 < r := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  have hd := (e.dg hr).differentiableAt.hasDerivAt
  refine ((hd.fun_mul (X.du r hr)).fun_add
    ((X.dq r hr).fun_div (hasDerivAt_id' r) hp.ne')).congr_deriv ?_
  unfold y potential
  field_simp
  ring

def leftE (r : ℝ) := X.v r^2+(w^2-centrifugal e r*Λ)*X.u r^2
def rightE (r : ℝ) := X.p r^2+(w^2-potential e Λ r)*X.y r^2

lemma dleft {d : ℝ} (hr : 1 < r) (hd : HasDerivAt (centrifugal e) d r) :
    HasDerivAt X.leftE (-4*X.v r^2/r-d*Λ*X.u r^2) r := by
  have hp : 0 < r := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  refine (((X.dv hr).fun_pow 2).add
    (((hd.mul_const Λ).const_sub (w^2)).mul ((X.du r hr).fun_pow 2))).congr_deriv ?_
  simp only [v,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

lemma dright {d : ℝ} (hr : 1 < r) (hd : HasDerivAt (potential e Λ) d r) :
    HasDerivAt X.rightE (-(d*X.y r^2)) r := by
  refine (((X.dp hr).fun_pow 2).add
    ((hd.const_sub (w^2)).mul ((X.dy hr).fun_pow 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

end Mode

/-- Two quadratures of a unit horizon wave. A single conserved flux
and the two asymptotic free energies fix the incident normalization. -/
structure Scattering (e : Exterior) (Λ w B : ℝ) where
  re : Mode e Λ w
  im : Mode e Λ w
  flux : ∀ r, 1 < r → re.flux im r = w
  horizon : Tendsto (fun r => re.left r + im.left r) (𝓝[>] 1) (𝓝 (2*w^2))
  infinity : Tendsto (fun r => re.right r + im.right r) atTop (𝓝 B)

namespace Scattering

variable (h : Scattering e Λ w B)
include h

theorem lower : 2*w^2 ≤ B := by
  apply ge_of_tendsto h.infinity
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have he := (h.re.flux_p h.im hr).trans (h.flux r hr)
  unfold Mode.right
  linarith only [congrArg (fun x => w*x) he,sq_nonneg (w*h.re.y r-h.im.p r),
    sq_nonneg (w*h.im.y r+h.re.p r)]

end Scattering

structure Turning (e : Exterior) (Λ w L R : ℝ) : Prop where
  left : 1 < L
  cap : L ≤ 5/4
  far : 12 ≤ R
  at_left : centrifugal e L * Λ = w^2
  at_right : potential e Λ R = w^2
  increasing : ∀ r ∈ Ioc 1 L, ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 ≤ d
  decreasing : ∀ r ∈ Ici R, ∃ d, HasDerivAt (potential e Λ) d r ∧ d ≤ 0
  tail : ∀ r, R ≤ r → 0 ≤ potential e Λ r
  inner : ∀ r ∈ Icc L 6, w^2 ≤ centrifugal e r * Λ
  outer : ∀ r ∈ Icc 6 R, w^2 ≤ potential e Λ r

namespace Turning
variable (h : Turning e Λ w L R)
include h

lemma left_cut (hΛ : 0 ≤ Λ) (z : Scattering e Λ w B) :
    (z.re.q L)^2 + (z.im.q L)^2 ≤ 2*w^2*L^4 := by
  have hm (X : Mode e Λ w) : AntitoneOn X.leftE (Ioc 1 L) := by
    apply Transfer.anti_of_deriv (convex_Ioc _ _)
    intro r hr
    obtain ⟨d,hd,hd'⟩ := h.increasing r hr
    have hp := zero_lt_one.trans hr.1
    exact ⟨_,X.dleft hr.1 hd,sub_nonpos.mpr
      (le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hp.le) (by positivity))⟩
  have he (X : Mode e Λ w) (r : ℝ) (hr : r ∈ Ioc 1 L) : X.v L^2 ≤ X.left r := by
    have hp : 0 ≤ centrifugal e r :=
      div_nonneg (mul_nonneg (e.A_pos hr.1.le).le (e.speed_bounds hr.1).1.le) (sq_nonneg _)
    have hh := hm X hr (right_mem_Ioc.mpr h.left) hr.2
    rw [Mode.leftE,h.at_left,sub_self,zero_mul,add_zero] at hh
    unfold Mode.leftE at hh
    unfold Mode.left
    linarith only [hh,mul_nonneg (mul_nonneg hp hΛ) (sq_nonneg (X.u r))]
  have hh : z.re.v L^2+z.im.v L^2 ≤ 2*w^2 := by
    apply ge_of_tendsto z.horizon
    filter_upwards [Ioc_mem_nhdsGT h.left] with r hr
    exact add_le_add (he z.re r hr) (he z.im r hr)
  have hp := zero_lt_one.trans h.left
  unfold Mode.v at hh
  field_simp at hh
  linarith

lemma right_cut (z : Scattering e Λ w B) : z.re.p R^2 + z.im.p R^2 ≤ B := by
  have hm (X : Mode e Λ w) : MonotoneOn X.rightE (Ici R) := by
    apply Transfer.mono_of_deriv (convex_Ici _)
    intro r hr
    obtain ⟨d,hd,hd'⟩ := h.decreasing r hr
    exact ⟨_,X.dright (lt_of_lt_of_le (by linarith [h.far]) hr) hd,
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hd' (sq_nonneg _))⟩
  have he (X : Mode e Λ w) (r : ℝ) (hr : R ≤ r) (hp : 0 ≤ potential e Λ r) :
      X.p R^2 ≤ X.right r := by
    have hh := hm X (mem_Ici.mpr le_rfl) hr hr
    rw [Mode.rightE,h.at_right,sub_self,zero_mul,add_zero] at hh
    unfold Mode.rightE at hh
    unfold Mode.right
    linarith only [hh,mul_nonneg hp (sq_nonneg (X.y r))]
  apply ge_of_tendsto z.infinity
  filter_upwards [eventually_ge_atTop R] with r hr
  have hp := h.tail r hr
  exact add_le_add (he z.re r hr hp) (he z.im r hr hp)

/-- The nonzero flux selects exactly the real solution with initial
values (1,0) at the inner turning point. -/
theorem transfer (hΛ : 0 ≤ Λ) (hw : 0 < w) (z : Scattering e Λ w B) :
    ∃ X : Mode e Λ w, X.u L = 1 ∧ X.q L = 0 ∧ X.p R^2 ≤ 8*B := by
  let X := z.re.mix z.im (z.im.q L/w) (-(z.re.q L)/w)
  have he := z.flux L h.left
  unfold Mode.flux at he
  refine ⟨X,?_,?_,?_⟩
  · simp only [X,Mode.mix]
    field_simp
    linarith only [he]
  · simp only [X,Mode.mix]
    ring
  · have hh : X.p R^2*w^2 ≤
        (z.re.q L^2+z.im.q L^2)*(z.re.p R^2+z.im.p R^2) := by
      unfold X
      rw [Mode.p_mix,← mul_pow,show
        (z.im.q L/w*z.re.p R + -(z.re.q L)/w*z.im.p R)*w =
          z.im.q L*z.re.p R-z.re.q L*z.im.p R by field_simp; ring]
      linarith only [sq_nonneg (z.re.q L*z.re.p R+z.im.q L*z.im.p R)]
    have hp : 0 ≤ B := le_trans (by positivity) z.lower
    apply le_of_mul_le_mul_right _ (pow_pos hw 2)
    refine hh.trans ((mul_le_mul (h.left_cut hΛ z) (h.right_cut z)
      (by positivity) (by positivity)).trans ?_)
    have hl := pow_le_pow_left₀ (zero_lt_one.trans h.left).le h.cap 4
    have hl' : L^4 ≤ 4 := by norm_num at hl; linarith
    linarith only [mul_le_mul_of_nonneg_right hl' (mul_nonneg (sq_nonneg w) hp)]

end Turning
end HawkingRadiation.Angular
