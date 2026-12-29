import HawkingRadiation.ProfileCertMetric

/-! # A posteriori control of the two geometry variables and the optical rate -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

def ε : ℝ := 1/10^30

private theorem combine {d h a b x y : ℝ} (hh : 0 < h)
    (ha : |d-h*a| ≤ 2*h*δ) (hb : |a-b| ≤ |x|+|y|+4096*δ) :
    |d-b*h| ≤ h*(|x|+|y|+budget) := by
  rw [show d-b*h = (d-h*a) + h*(a-b) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos hh]
  unfold budget
  linarith only [ha,mul_le_mul_of_nonneg_left hb hh.le,mul_pos hh δ_pos]

private theorem energy_rate {x y dx dy h : ℝ} (hh : 0 < h)
    (hdx : |dx| ≤ h*(|x|+|y|+budget)) (hdy : |dy| ≤ h*(|x|+|y|+budget)) :
    2*x*dx + 2*y*dy ≤ 6*h*(x^2+y^2+budget^2) := by
  have hx : x*dx ≤ |x| * (h*(|x|+|y|+budget)) := (le_abs_self (x*dx)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdx (abs_nonneg x))
  have hy : y*dy ≤ |y| * (h*(|x|+|y|+budget)) := (le_abs_self (y*dy)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdy (abs_nonneg y))
  have h₁ := sq_nonneg (|x|-|y|)
  have h₂ := sq_nonneg (|x|-budget)
  have h₃ := sq_nonneg (|y|-budget)
  rw [sub_sq,sq_abs,sq_abs] at h₁
  rw [sub_sq,sq_abs] at h₂ h₃
  have he : 2*|x| *(|x|+|y|+budget)+2*|y| *(|x|+|y|+budget) ≤
      6*(x^2+y^2+budget^2) := by
    linarith only [h₁,h₂,h₃,sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y,sq_nonneg budget]
  linarith only [hx,hy,mul_le_mul_of_nonneg_left he hh.le]

namespace Trial

variable {u : Params} {e : Data} {y : ℝ} {p : Trial} {z : Bool}

theorem Local.costG_mono (c : p.Local u z) (s : Setup u e)
    (ha : ∀ y ∈ Icc (0:ℝ) 1, (p.atPoint y).GoodA u e) :
    AntitoneOn (fun y => (p.atPoint y).costG u e) (Icc (0:ℝ) 1) := by
  let X (y : ℝ) := p.X y - fieldX u e (p.x y)
  let Y (y : ℝ) := p.Y y - fieldY u e (p.x y)
  let J (y : ℝ) := exp (-6*(p.x y+1))*(X y^2+Y y^2+budget^2)
  have hdec (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      ∃ v, HasDerivAt J v y ∧ v ≤ 0 := by
    let r := u.r (p.x y)
    let E := e.A r
    let U := fieldX u e (p.x y)
    let V := fieldY u e (p.x y)
    let dX := deriv p.X y-rateX u.d r E U V*p.h
    let dY := deriv p.Y y-rateY u.d r E U V*p.h
    have hr := s.range (c.xmem hy)
    have hE : E ∈ Icc (9/10:ℝ) 1 := ⟨s.Amin _,(e.A_range _).2⟩
    have hV : |p.A y-E| ≤ 16*δ := ha y hy
    have hdX : HasDerivAt X dX y :=
      (c.dX y).hasDerivAt.fun_sub ((s.fieldX_d (c.xmem hy)).comp y (p.dx y))
    have hdY : HasDerivAt Y dY y :=
      (c.dY y).hasDerivAt.fun_sub ((s.fieldY_d (c.xmem hy)).comp y (p.dx y))
    have hbX : |dX| ≤ p.h*(|X y|+|Y y|+budget) := by
      exact combine (x := X y) (y := Y y) c.width ((c.rX s hy).trans
        (by linarith only [mul_pos c.width δ_pos]))
        (rateX_diff s hr.1 hE hV (c.Y y hy))
    have hbY : |dY| ≤ p.h*(|X y|+|Y y|+budget) := by
      exact combine (x := X y) (y := Y y) c.width (c.rY s hy)
        (rateY_diff s hr hE (c.lapse y hy).1 hV (c.X y hy))
    have hb := energy_rate c.width hbX hbY
    refine ⟨_,((((p.dx y).add_const 1).const_mul (-6)).exp).fun_mul
      (((hdX.fun_pow 2).fun_add (hdY.fun_pow 2)).add_const (budget^2)),?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [mul_le_mul_of_nonneg_left hb (exp_pos (-6*(p.x y+1))).le]
  have hJ (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ J y := by
    obtain ⟨_,hd,_⟩ := hdec y hy
    exact hd.differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun s hs => (hJ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hJ s (interior_subset hs)).differentiableWithinAt) ?_
  intro y hy
  obtain ⟨_,hd,hv⟩ := hdec y (interior_subset hy)
  exact hd.deriv.trans_le hv


theorem Local.forward (c : p.Local u z) (s : Setup u e)
    (ha : ∀ y ∈ Icc (0:ℝ) 1, (p.atPoint y).GoodA u e)
    (hh : (p.atPoint 0).costG u e ≤ 3*budget^2) (hy : y ∈ Icc (0:ℝ) 1) :
    (p.atPoint y).costG u e ≤ 3*budget^2 :=
  (c.costG_mono s ha (left_mem_Icc.mpr zero_le_one) hy hy.1).trans hh

theorem Local.optical_rate (c : p.Local u z) (s : Setup u e)
    (hy : y ∈ Icc (0:ℝ) 1) (ha : (p.atPoint y).GoodA u e)
    (hg : (p.atPoint y).GoodG u e) :
    |p.T y - u.d / e.model.g (u.r (p.x y))| ≤ ε := by
  let r := u.r (p.x y)
  let A := e.A r
  let X := fieldX u e (p.x y)
  have hr : r ∈ Icc (1:ℝ) 7 := s.range (c.xmem hy)
  have hp := zero_lt_one.trans_le hr.1
  have he : |p.X y-X| ≤ 2000*budget := hg.1
  have hv : |p.A y-A| ≤ 16*δ := ha
  have hh : 1/4 ≤ X := by
    have hu := (abs_le.mp he).2
    rw [budget,δ_eq] at hu
    linarith only [hu,(c.X y hy).1]
  have hx : 0 < X := by linarith
  have heq : X * (u.d / e.model.g r) = A*r := by
    have hd := s.d.1
    have h₁ := e.A_pos r
    have h₂ : 0 < e.H e.profile r := e.solves.layer_H_pos (e.lo_gt.trans_le (s.interval (c.xmem hy)).1)
    change e.A r^2 * e.H e.profile r/u.d * (u.d/(e.A r*(e.H e.profile r/r))) = e.A r*r
    field_simp
  have hb : |p.T y*(p.X y-X)| ≤ 8*(2000*budget) := by
    rw [abs_mul]
    exact mul_le_mul (c.T y hy) he (abs_nonneg _) (by norm_num)
  have hc : |(p.A y-A)*r| ≤ 16*δ*7 := by
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_mul hv hr.2 hp.le ((abs_nonneg _).trans hv)
  have hl := c.optical y hy
  have hq : X * (p.T y - u.d / e.model.g r) =
      (p.T y*p.X y-p.A y*r)-p.T y*(p.X y-X) + (p.A y-A)*r := by
    rw [mul_sub,heq]
    ring
  apply le_of_mul_le_mul_left _ hx
  rw [← abs_of_pos hx,← abs_mul,abs_of_pos hx,hq]
  refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add hl hb)) hc).trans ?_)
  rw [ε,budget,δ_eq]
  linarith only [hh]

end Trial
end HawkingRadiation.ProfileCert
