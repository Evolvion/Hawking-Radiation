import HawkingRadiation.ProfileCertLogistic

/-! # Error propagation from χ(0)=1/2 by a weighted squared error -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

def Point.costχ (w : Point) (z : Bool) :=
  exp (-5*sign z*w.x) * ((w.P-chi w.x)^2 + δ^2)

def Point.Goodχ (w : Point) := |w.P-chi w.x| ≤ 16*δ

theorem Point.costχ_center {w : Point} (hw : w.x = 0) (hp : w.P = 1/2) (z : Bool) :
    w.costχ z = δ^2 := by simp [Point.costχ,hw,hp,cutoff_zero]

theorem Point.goodχ_of_cost {w : Point} {z : Bool} (hx : w.x ∈ Icc (-1:ℝ) 1)
    (hc : w.costχ z ≤ δ^2) : w.Goodχ := by
  have hb : 5 * sign z * w.x ≤ 5 := by
    cases z <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;> linarith [hx.1,hx.2]
  have hu : exp (5*sign z*w.x) ≤ 256 :=
    (exp_le_exp.mpr hb).trans (by
      rw [show (5:ℝ) = (5:ℕ)*1 by norm_num,exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 5).trans (by norm_num))
  have hh := (mul_le_mul_of_nonneg_left hc (exp_pos (5*sign z*w.x)).le).trans
    (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [Point.costχ,←mul_assoc,←exp_add,show 5*sign z*w.x + -5*sign z*w.x = 0 by ring,
    exp_zero,one_mul] at hh
  refine (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) δ_pos.le)).mp ?_
  rw [sq_abs]
  nlinarith only [hh,sq_nonneg δ]

private theorem weighted_rate {d s P C h v : ℝ} (z : Bool)
    (hh : 0 < h) (hs : -2 ≤ sign z*s*(1-P-C))
    (hr : |d + h*s*P*(1-P)| ≤ h*δ)
    (hv : v = d - -s*C*(1-C)*h) :
    sign z*(2*(P-C)*v) ≤ 5*h*((P-C)^2+δ^2) := by
  have hb := mul_le_mul_of_nonneg_left hs (mul_nonneg hh.le (sq_nonneg (P-C)))
  have he : |sign z| = 1 := by cases z <;> simp [sign]
  have hu := mul_le_mul_of_nonneg_left hr (abs_nonneg (P-C))
  have hm := le_abs_self (sign z*(P-C)*(d+h*s*P*(1-P)))
  rw [abs_mul,abs_mul (sign z),he,one_mul] at hm
  have hs' := hm.trans hu
  have hq := mul_le_mul_of_nonneg_left (sq_nonneg (|P-C|-δ)) hh.le
  rw [sub_sq,sq_abs] at hq
  rw [hv]
  linarith only [hb,hs',hq,mul_nonneg hh.le (sq_nonneg δ)]

namespace Trial

variable {p : Trial} {u : Params} {z : Bool} {y : ℝ}

theorem Local.costχ_mono (c : p.Local u z) :
    AntitoneOn (fun s => sign z * (p.atPoint s).costχ z) (Icc (0:ℝ) 1) := by
  let G (s : ℝ) := p.P s-chi (p.x s)
  let F (s : ℝ) := sign z * (exp (-5*sign z*p.x s) * (G s^2+δ^2))
  have hx : Continuous p.x := continuous_iff_continuousAt.mpr (fun x => (p.dx x).continuousAt)
  have hc : Continuous G := c.dP.continuous.sub (chi_smooth.continuous.comp hx)
  have hf : Continuous F := by unfold F; fun_prop
  have hdec (s : ℝ) (hs : s ∈ interior (Icc (0:ℝ) 1)) :
      ∃ v, HasDerivAt F v s ∧ v ≤ 0 := by
    rw [interior_Icc] at hs
    let C := chi (p.x s)
    let w := deriv p.P s - -slope (p.x s)*C*(1-C)*p.h
    have hg : HasDerivAt G w s :=
      (c.dP s).hasDerivAt.fun_sub ((cutoff_d (c.xopen hs)).comp s (p.dx s))
    have hr := weighted_rate z c.width (c.rate (Ioo_subset_Icc_self hs)) (c.cutoff_residual hs)
      (show w = deriv p.P s - -slope (p.x s)*C*(1-C)*p.h from rfl)
    change sign z*(2*G s*w) ≤ 5*p.h*(G s^2+δ^2) at hr
    refine ⟨_,((((p.dx s).const_mul (-5*sign z)).exp).fun_mul
      ((hg.fun_pow 2).add_const (δ^2))).const_mul (sign z),?_⟩
    have hsg : sign z ^ 2 = 1 := by cases z <;> simp [sign]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    have h' := mul_le_mul_of_nonneg_left hr (exp_pos (-5*sign z*p.x s)).le
    linear_combination h' - 5*p.h*exp (-5*sign z*p.x s)*(G s^2+δ^2) * hsg
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hf.continuousOn ?_ ?_
  · intro s hs
    obtain ⟨_,hd,_⟩ := hdec s hs
    exact hd.differentiableAt.differentiableWithinAt
  intro s hs
  obtain ⟨_,hd,hv⟩ := hdec s hs
  exact hd.deriv.trans_le hv

theorem Local.costχ_right (c : p.Local u true) (h : (p.atPoint 0).costχ true ≤ δ^2)
    (hy : y ∈ Icc (0:ℝ) 1) : (p.atPoint y).costχ true ≤ δ^2 := by
  have hh := c.costχ_mono (left_mem_Icc.mpr zero_le_one) hy hy.1
  simpa only [sign,ite_true,one_mul] using hh.trans (mul_le_mul_of_nonneg_left h
    (show 0 ≤ sign true by simp [sign]))

theorem Local.costχ_left (c : p.Local u false) (h : (p.atPoint 1).costχ false ≤ δ^2)
    (hy : y ∈ Icc (0:ℝ) 1) : (p.atPoint y).costχ false ≤ δ^2 := by
  have hh := c.costχ_mono hy (right_mem_Icc.mpr zero_le_one) hy.2
  simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,neg_le_neg_iff] at hh
  exact hh.trans h

end Trial
end HawkingRadiation.ProfileCert
