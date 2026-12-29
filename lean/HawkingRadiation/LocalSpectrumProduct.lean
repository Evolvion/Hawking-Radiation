import HawkingRadiation.Adjoint

/-! # A frequency addition inequality for the incoming loss

Multiply two real adjoint rows as complex numbers. The product satisfies
the equation at the sum frequency up to a single real forcing term,
the product of the vertical components times the drag. Each such
component is controlled in squared integral by its own energy loss.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
namespace LocalSpectrum
open Transfer

variable {g : ℝ → ℝ} {a t p q z r s : ℝ}
  {P : Solution g p (Ioi t)} {Q : Solution g q (Ioi t)} {Z : Solution g z (Ioi t)}

def loss (P : Solution g p (Ioi t)) (a : ℝ) := 1-Complex.normSq (P.field a)

theorem loss_nonneg (hi : Incoming P) (ht : 0 < t) (ha : t < a) :
    0 ≤ loss P a := sub_nonneg.mpr (hi.contracts ht ha).rows.1

theorem row_limit (hi : Incoming P) (ht : 0 < t) (a : ℝ) :
    Tendsto (P.rowEnergy a) (𝓝[>] t) (𝓝 (Complex.normSq (P.field a))) := by
  have hh := FreeEnd.direction hi (by norm_num) (P.field a).im (-(P.field a).re)
  have he : Tendsto (P.terminal a).energy (𝓝[>] t) (𝓝 (Complex.normSq (P.field a))) := by
    rw [Complex.normSq_apply]
    rw [neg_sq,add_comm,sq,sq] at hh
    apply hh.congr'
    exact .of_forall fun _ => (P.mix_energy _ _ _).symm
  have hx : Tendsto (fun r : ℝ => r) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
  have hu := (((hx.pow 4).mul he).div_const (t^4))
  rw [mul_div_cancel_left₀ _ (by positivity : t^4 ≠ 0)] at hu
  exact hu.congr' (.of_forall fun r => (P.rowEnergy_eq a r).symm)

section
variable (a P Q Z)

def X (r : ℝ) := Z.rowA a r - (P.rowA a r*Q.rowA a r-P.rowB a r*Q.rowB a r)
def Y (r : ℝ) := Z.rowB a r - (P.rowA a r*Q.rowB a r+P.rowB a r*Q.rowA a r)
def H (r : ℝ) := X a P Q Z r ^ 2 + Y a P Q Z r ^ 2

theorem dX (hz : z = p+q) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (X a P Q Z) (z*Y a P Q Z r/g r+4*P.rowB a r*Q.rowB a r/r) r := by
  apply ((Z.drowA a hr).fun_sub (((P.drowA a hr).fun_mul (Q.drowA a hr)).fun_sub
    ((P.drowB a ht hr).fun_mul (Q.drowB a ht hr)))).congr_deriv
  unfold Y
  subst z
  ring

theorem dY (hz : z = p+q) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (Y a P Q Z) (2*Y a P Q Z r/r-z*X a P Q Z r/g r) r := by
  apply ((Z.drowB a ht hr).fun_sub (((P.drowA a hr).fun_mul (Q.drowB a ht hr)).fun_add
    ((P.drowB a ht hr).fun_mul (Q.drowA a hr)))).congr_deriv
  unfold X Y
  subst z
  ring

theorem dH (hz : z = p+q) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (H a P Q Z)
      ((4*Y a P Q Z r^2+8*X a P Q Z r*P.rowB a r*Q.rowB a r)/r) r := by
  apply (((dX a P Q Z hz ht hr).fun_pow 2).fun_add
    ((dY a P Q Z hz ht hr).fun_pow 2)).congr_deriv
  ring

private theorem algebra {X Y U V R : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hs : 0 < s) (hX : |X| ≤ R) :
    0 ≤ 2*((4*Y^2+8*X*U*V)/r/(2*R))+s*(4*U^2/r)+4*V^2/r/s := by
  have hh : -(R*(s^2*U^2+V^2)) ≤ 2*s*X*U*V := by
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX
      (abs_nonneg (U*V))) (show 0 ≤ 2*s by positivity)
    rw [← abs_mul,← abs_of_pos (show 0 < 2*s by positivity),← abs_mul] at hu
    have hv := (abs_le.mp hu).1
    have hi := mul_nonneg hR.le (sq_nonneg (s*|U|-|V|))
    rw [abs_of_pos (show 0 < 2*s by positivity),abs_mul] at hv
    have hj : 0 ≤ R*(s^2*U^2-2*s*|U| *|V|+V^2) := by
      rwa [sub_sq,mul_pow,sq_abs,sq_abs,show 2*(s*|U|)*|V|=2*s*|U| *|V| by ring] at hi
    linarith only [hv,hj]
  field_simp
  linarith only [hh,mul_nonneg hs.le (sq_nonneg Y)]

theorem growth (hz : z = p+q) (ht : 0 < t) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (fun r => 2*√(H a P Q Z r+ε) +
      s*P.rowEnergy a r + Q.rowEnergy a r/s) (Ioi t) := by
  apply mono_of_deriv (convex_Ioi _)
  intro r hr
  have hh : 0 < H a P Q Z r+ε := by unfold H; positivity
  refine ⟨_,(((((dH a P Q Z hz ht hr).add_const ε).sqrt hh.ne').const_mul 2).fun_add
    ((P.drowEnergy a ht hr).const_mul s)).fun_add ((Q.drowEnergy a ht hr).div_const s),?_⟩
  apply algebra (sqrt_pos.mpr hh) (ht.trans hr) hs
  apply abs_le_sqrt
  unfold H
  linarith only [sq_nonneg (Y a P Q Z r),hε]

end

private theorem energy_pair {A B C D : ℝ} (h₁ : A^2+B^2 ≤ 1) (h₂ : C^2+D^2 ≤ 1) :
    |(A^2+B^2)-(C^2+D^2)| ≤ 4*√((A-C)^2+(B-D)^2) := by
  let R := √((A-C)^2+(B-D)^2)
  have hu {u v : ℝ} (h : u^2+v^2 ≤ 1) : |u| ≤ 1 :=
    abs_le_of_sq_le_sq (by linarith only [h,sq_nonneg v]) zero_le_one
  have hy : |A+C| ≤ 2 := (abs_add_le ..).trans (by linarith only [hu h₁,hu h₂])
  have hx : |B+D| ≤ 2 := (abs_add_le ..).trans
    (by linarith only [hu ((add_comm _ _).trans_le h₁),hu ((add_comm _ _).trans_le h₂)])
  have hl : |A-C| ≤ R := abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hr : |B-D| ≤ R := abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [add_sub_add_comm,sq_sub_sq,sq_sub_sq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul hy hl (abs_nonneg _) (by norm_num),
    mul_le_mul hx hr (abs_nonneg _) (by norm_num)]

theorem pair_bound (hp : Incoming P) (hq : Incoming Q) (hz : Incoming Z)
    (he : z = p+q) (ht : 0 < t) (ha : t < a) (hs : 0 < s) (hr : r ∈ Ioc t a) :
    |Z.rowEnergy a r-P.rowEnergy a r*Q.rowEnergy a r| ≤
      2*(s*(1-P.rowEnergy a r)+(1-Q.rowEnergy a r)/s) := by
  have hh : 2*√(H a P Q Z r) + s*P.rowEnergy a r + Q.rowEnergy a r/s ≤ s+1/s := by
    have hu : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hi := (((hu.const_add (H a P Q Z r)).sqrt.const_mul 2).add_const
      (s*P.rowEnergy a r)).add_const (Q.rowEnergy a r/s)
    have hj := ((hu.sqrt.const_mul 2).add_const s).add_const (1/s)
    simp only [add_zero,sqrt_zero,mul_zero,zero_add] at hi hj
    apply le_of_tendsto_of_tendsto hi hj
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := growth a P Q Z he ht (s := s) hs (ε := ε) hε hr.1 ha hr.2
    have hH : H a P Q Z a = 0 := by
      simp only [H,X,Y,(hp.row_at_wall ht ha).1,(hp.row_at_wall ht ha).2,
        (hq.row_at_wall ht ha).1,(hq.row_at_wall ht ha).2,
        (hz.row_at_wall ht ha).1,(hz.row_at_wall ht ha).2]
      norm_num
    have hP : P.rowEnergy a a = 1 := by simp [Solution.rowEnergy,hp.row_at_wall ht ha]
    have hQ : Q.rowEnergy a a = 1 := by simp [Solution.rowEnergy,hq.row_at_wall ht ha]
    simpa only [hH,hP,hQ,zero_add,mul_one] using h
  have hid : (P.rowA a r*Q.rowA a r-P.rowB a r*Q.rowB a r)^2+
      (P.rowA a r*Q.rowB a r+P.rowB a r*Q.rowA a r)^2 =
      P.rowEnergy a r*Q.rowEnergy a r := by unfold Solution.rowEnergy; ring
  have hk := (mul_le_of_le_one_left ((Complex.normSq_nonneg _).trans (hq.row_bounds ht ha hr).1)
    (hp.row_bounds ht ha hr).2).trans (hq.row_bounds ht ha hr).2
  rw [← hid]
  exact (energy_pair (hz.row_bounds ht ha hr).2 (hid.le.trans hk)).trans
    (by unfold H X Y at hh; simp only [div_eq_mul_inv] at hh ⊢; linarith only [hh])

/-- Addition in frequency, with arbitrarily small relative cost at p. -/
theorem addition (hp : Incoming P) (hq : Incoming Q) (hz : Incoming Z)
    (he : z = p+q) (ht : 0 < t) (ha : t < a) (hs : 0 < s) :
    |loss Z a-loss P a| ≤ 2*s*loss P a+(1+2/s)*loss Q a := by
  have hp' := row_limit hp ht a
  have hq' := row_limit hq ht a
  have hz' := row_limit hz ht a
  have hk := ((hz'.sub (hp'.mul hq')).abs)
  have hl := (((hp'.const_sub 1).const_mul s).add ((hq'.const_sub 1).div_const s)).const_mul 2
  have hu := le_of_tendsto_of_tendsto hk hl (Eventually.mono (show ∀ᶠ r in 𝓝[>] t, r ∈ Ioc t a from Ioc_mem_nhdsGT ha)
    (fun _ hr => pair_bound hp hq hz he ht ha hs hr))
  rw [loss,loss,loss,sub_sub_sub_cancel_left,abs_sub_comm]
  have hi := mul_le_of_le_one_left (sub_nonneg.mpr (hq.contracts ht ha).rows.1)
    (hp.contracts ht ha).rows.1
  have hj := mul_nonneg (Complex.normSq_nonneg (P.field a))
    (sub_nonneg.mpr (hq.contracts ht ha).rows.1)
  simp only [div_eq_mul_inv] at hu ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,hi,hj,
    (hq.contracts ht ha).rows.1]
end LocalSpectrum

end HawkingRadiation
