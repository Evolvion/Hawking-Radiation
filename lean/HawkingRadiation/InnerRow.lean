import HawkingRadiation.InnerWall

/-! # Real adjoint row at a displaced wall

The real part of the outgoing impedance is put in the initial value.
Both components of the resulting backward row are real. Its energy
is nonincreasing towards the horizon. This encodes the nonlinear
impedance correction without complex Riccati denominators.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Transfer

variable {e : Exterior} {k t ρ m y x D N : ℝ} {M : ℂ}

def energy (A V : ℝ → ℝ) (x : ℝ) := A x ^ 2 + x^4 * V x ^ 2

structure Row (e : Exterior) (t k ρ m : ℝ) where
  A : ℝ → ℝ
  V : ℝ → ℝ
  initial : A ρ = 1 ∧ V ρ = m
  dA : ∀ x > 1, HasDerivAt A (k*t*x^2*V x/e.g x) x
  dV : ∀ x > 1, HasDerivAt V (-(k*t*A x/(e.g x*x^2))) x

namespace Row

variable (w : Row e t k ρ m)

def E := energy w.A w.V

theorem start : w.E ρ = 1 + ρ^4*m^2 := by
  rw [E,energy,w.initial.1,w.initial.2,one_pow]

theorem dE (hx : 1 < x) : HasDerivAt w.E (4*x^3*w.V x^2) x := by
  have hg := (e.speed_bounds hx).1
  have hx' := zero_lt_one.trans hx
  apply (((w.dA x hx).fun_pow 2).fun_add
    (((hasDerivAt_id' x).fun_pow 4).fun_mul ((w.dV x hx).fun_pow 2))).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem mono : MonotoneOn w.E (Ioi 1) := by
  apply Transfer.mono_of_deriv (convex_Ioi _)
  intro x hx
  have := zero_lt_one.trans (show 1 < x from hx)
  exact ⟨_,w.dE hx,by positivity⟩

theorem bound (hx : x ∈ Ioc 1 ρ) (hm : ρ^4*m^2 ≤ 1) :
    |w.A x| ≤ 2 ∧ |w.V x| ≤ 2 := by
  have he := w.mono hx.1 (hx.1.trans_le hx.2) hx.2
  rw [w.start, E, energy] at he
  have hf := mul_le_mul_of_nonneg_right (one_le_pow₀ hx.1.le (n := 4)) (sq_nonneg (w.V x))
  constructor <;> apply le_of_sq_le_sq _ (by norm_num) <;> rw [sq_abs] <;>
    linarith only [he,hf,hm,sq_nonneg (w.V x),sq_nonneg (w.A x)]

end Row

variable (Q : Solution (thermal e t) k (Ioi t))

def endpoint (ρ m : ℝ) : ℂ :=
  Q.field (t*ρ) + ((ρ^2*m:ℝ):ℂ)*Q.velocity (t*ρ)

def terminal (ρ m : ℝ) := Q.mix (endpoint Q ρ m).im (-(endpoint Q ρ m).re)

def U (ρ m x : ℝ) := x^2 * (terminal Q ρ m).v (t*x)

def V (ρ m x : ℝ) := -(terminal Q ρ m).u (t*x)

theorem row_initial (hi : Incoming Q) (ht : 0 < t) (hρ : 1 < ρ) (m : ℝ) :
    U Q ρ m ρ = 1 ∧ V Q ρ m ρ = m := by
  have hx := zero_lt_one.trans hρ
  have ha := hi.area ht (lt_mul_of_one_lt_right ht hρ)
  simp only [wedge,Solution.field,Solution.velocity] at ha
  simp only [U,V,terminal,endpoint,Solution.field,Solution.velocity,Solution.mix,Wave.combine,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  field_simp at ha
  constructor
  · linarith only [ha]
  linarith only [congrArg (fun z => z*m) ha]

def adjoint (hi : Incoming Q) (ht : 0 < t) (hρ : 1 < ρ) (m : ℝ) : Row e t k ρ m where
  A := U Q ρ m
  V := V Q ρ m
  initial := row_initial Q hi ht hρ m
  dA x hx := by
    have hh := lt_mul_of_one_lt_right ht hx
    have hx' := zero_lt_one.trans hx
    apply ((((hasDerivAt_id' x).fun_pow 2).fun_mul
      (((terminal Q ρ m).dv hh (ht.trans hh)).comp x ((hasDerivAt_id' x).const_mul t)))).congr_deriv
    simp only [Function.comp_apply,V,thermal,mul_div_cancel_left₀ _ ht.ne',Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring
  dV x hx := by
    have hx' := zero_lt_one.trans hx
    apply ((((terminal Q ρ m).du (lt_mul_of_one_lt_right ht hx)).comp x
      ((hasDerivAt_id' x).const_mul t)).neg).congr_deriv
    simp only [U,thermal,mul_div_cancel_left₀ _ ht.ne']
    field_simp

theorem row_limit (hi : Incoming Q) (ht : 0 < t) (hρ : 1 < ρ) (m : ℝ) :
    Tendsto (adjoint Q hi ht hρ m).E (𝓝[>] 1) (𝓝 (Complex.normSq (endpoint Q ρ m))) := by
  have hu : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hv : Tendsto (fun r : ℝ => t*r) (𝓝[>] 1) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_one] using hu.const_mul t
    · filter_upwards [self_mem_nhdsWithin] with x hx using lt_mul_of_one_lt_right ht hx
  have hp := (FreeEnd.direction hi (by norm_num) (endpoint Q ρ m).im (-(endpoint Q ρ m).re)).comp hv
  have hz : Tendsto (fun r => (terminal Q ρ m).energy (t*r)) (𝓝[>] 1)
      (𝓝 (Complex.normSq (endpoint Q ρ m))) := by
    rw [Complex.normSq_apply]
    rw [neg_sq,add_comm,sq,sq] at hp
    apply hp.congr'
    exact .of_forall fun _ => (Q.mix_energy _ _ _).symm
  have hh := (hu.pow 4).mul hz
  rw [one_pow,one_mul] at hh
  apply hh.congr'
  filter_upwards with x
  simp only [Row.E,energy,adjoint,U,V,Wave.energy]
  ring

/-- Exact projected denominator and the small imaginary tail. -/
structure Projected (e : Exterior) (t k ρ D N : ℝ) (M : ℂ) where
  row : Row e t k ρ (M.re/ρ^2)
  L : ℝ
  J : ℝ
  d : ℝ
  limit : Tendsto row.E (𝓝[>] 1) (𝓝 L)
  imaginary : M.im = (k*(t*ρ))^2*N
  tail : J ∈ Icc 0 (M.im^2)
  exact : d = L + 2*k^2*t^2*N + J
  floor : 1/ρ^4 ≤ d
  formula : D = N/d
  pos : 0 < N

variable {Q} {P : Solution (thermal e t) k (Ioi t)}

def project (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k) (hρ : 1 < ρ) :
    Projected e t k ρ (P.D Q (t*ρ)) (P.N (t*ρ)) (P.M (t*ρ)) := by
  let z := Q.field (t*ρ)
  let v := Q.velocity (t*ρ)
  let M := P.M (t*ρ)
  have ha := lt_mul_of_one_lt_right ht hρ
  have hp := zero_lt_one.trans hρ
  have hv : Complex.normSq v ≤ 1 := (hi.contracts ht ha).rows.2
  have hn := ho.N_pos ht.le hk ha
  have hI : M.im = (k*(t*ρ))^2*P.N (t*ρ) := ho.M_im ht.le ha
  have hw : wedge z v = -(1/ρ)^2 := by
    rw [show wedge z v = _ from hi.area ht ha]
    field_simp
  refine ⟨adjoint Q hi ht hρ (M.re/ρ^2),_,M.im^2 * Complex.normSq v,Complex.normSq (z + M*v),
    row_limit Q hi ht hρ _, hI, ⟨by have := Complex.normSq_nonneg v; positivity,
    mul_le_of_le_one_right (sq_nonneg _) hv⟩,?_,?_,ho.wall_eq ht hk ha Q,hn⟩
  · have hh : Complex.normSq (z + M*v) =
        Complex.normSq (z + (M.re:ℂ)*v) - 2*M.im*wedge z v + M.im^2*Complex.normSq v := by
      simp only [wedge,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    change Complex.normSq (z+M*v) = Complex.normSq (endpoint Q ρ (M.re/ρ^2)) + _ + _
    rw [endpoint, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'),hh,hw,hI]
    change _ = Complex.normSq (z + (M.re:ℂ)*v) + _ + _
    field_simp
    ring
  have hj : 0 ≤ M.im := hI.symm ▸ (by positivity : 0 ≤ (k*(t*ρ))^2*P.N (t*ρ))
  apply le_trans _ (ReferenceWave.flux_floor (z := z) hv hj (by rw [hw]; exact neg_nonpos.mpr (sq_nonneg _)))
  rw [hw,neg_sq,← pow_mul]
  simp

namespace Projected

variable (p : Projected e t k ρ D N M)

theorem d_pos (hρ : 1 < ρ) : 0 < p.d := by
  have := zero_lt_one.trans hρ
  exact lt_of_lt_of_le (by positivity) p.floor

include p in
theorem upper (hρ : 1 < ρ) : D ≤ ρ^4*N := by
  rw [p.formula,div_le_iff₀ (p.d_pos hρ)]
  have := zero_lt_one.trans hρ
  exact (le_mul_of_one_le_left p.pos.le ((div_le_iff₀ (by positivity)).mp p.floor)).trans_eq (by ring)

theorem L_le (hx : 1 < x) : p.L ≤ p.row.E x := by
  apply le_of_tendsto p.limit
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hx)] with z hz hz'
  exact p.row.mono hz hx (le_of_lt hz')

theorem station (hρ : 1 < ρ) : p.row.E ρ = 1 + M.re^2 := by
  have := zero_lt_one.trans hρ
  rw [p.row.start]
  field_simp

end Projected

end HawkingRadiation.Inner
