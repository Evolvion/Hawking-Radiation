import HawkingRadiation.FiniteLog

/-! # Telescoping bounds for the two zeta tails -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Finite.Precision

/- The endpoint expressions are short Euler--Maclaurin polynomials.
We verify each forward difference directly, avoiding a general remainder theorem. -/

def fiveLo (x : ℝ) := 1/(4*x^4)+1/(2*x^5)+5/(12*x^6)-7/(24*x^8)
def fiveHi (x : ℝ) := fiveLo x+1/(2*x^10)

theorem five_step {x : ℝ} (hx : 0 < x) :
    fiveLo x ≤ 1/x^5 + fiveLo (x+1) ∧ 1/x^5 + fiveHi (x+1) ≤ fiveHi x := by
  simp only [fiveHi,fiveLo]
  constructor <;> field_simp <;>
    apply sub_nonneg.mp <;> ring_nf <;> positivity

def lower (t : ℝ) := t-t^2/2
def upper (t : ℝ) := lower t+t^3/3-t^4/4+t^5/5

theorem log_step {t : ℝ} (ht : 0 ≤ t) :
    lower t ≤ log (1+t) ∧ log (1+t) ≤ upper t := by
  have dl (x : ℝ) : HasDerivAt lower (1-x) x := by
    refine ((hasDerivAt_id' x).fun_sub (((hasDerivAt_id' x).fun_pow 2).div_const 2)).congr_deriv ?_
    norm_num
  have du (x : ℝ) : HasDerivAt upper (1-x+x^2-x^3+x^4) x := by
    have d := hasDerivAt_id' x
    refine ((((dl x).fun_add ((d.fun_pow 3).div_const 3)).fun_sub
      ((d.fun_pow 4).div_const 4)).fun_add ((d.fun_pow 5).div_const 5)).congr_deriv ?_
    norm_num
  have dh (x : ℝ) (hx : x ∈ Ici (0:ℝ)) :
      HasDerivAt (fun s => log (1+s)) (1/(1+x)) x :=
    ((hasDerivAt_id' x).const_add 1).log (by have := mem_Ici.mp hx; positivity)
  have lm : MonotoneOn (fun s => log (1+s)-lower s) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => ((dh x hx).fun_sub (dl x)).continuousAt.continuousWithinAt)
      (fun x hx => ((dh x (interior_subset hx)).fun_sub (dl x)).hasDerivWithinAt)
    intro x hx
    have hp := mem_Ici.mp (interior_subset hx)
    field_simp
    nlinarith
  have um : MonotoneOn (fun s => upper s-log (1+s)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => ((du x).fun_sub (dh x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((du x).fun_sub (dh x (interior_subset hx))).hasDerivWithinAt)
    intro x hx
    have hp := mem_Ici.mp (interior_subset hx)
    field_simp
    ring_nf
    positivity
  have h₁ := lm (mem_Ici.mpr le_rfl) ht ht
  have h₂ := um (mem_Ici.mpr le_rfl) ht ht
  simp only [add_zero,log_one,show upper 0 = 0 by norm_num [upper,lower],
    show lower 0 = 0 by norm_num [lower],sub_self,sub_nonneg] at h₁ h₂
  exact ⟨h₁,h₂⟩

def sixLo (x L : ℝ) := (L/5+1/25)/x^5 + L/(2*x^6)
def sixHi (x L : ℝ) := sixLo x L+(6*L-1)/(12*x^7)

theorem six_algebra {x L : ℝ} (hx : 0 < x) (hL : 1 ≤ L) :
    sixLo x L ≤ L/x^6 + sixLo (x+1) (L+lower (1/x)) ∧
    L/x^6 + sixHi (x+1) (L+upper (1/x)) ≤ sixHi x L := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hL
  simp only [sixHi,sixLo,upper,lower]
  constructor <;> field_simp <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

theorem six_step {x : ℝ} (hx : 4 ≤ x) :
    sixLo x (log x) ≤ log x/x^6 + sixLo (x+1) (log (x+1)) ∧
    log x/x^6 + sixHi (x+1) (log (x+1)) ≤ sixHi x (log x) := by
  have hx' : 0 < x := by linarith
  have hL : 1 ≤ log x := by
    rw [le_log_iff_exp_le hx']
    exact exp_one_lt_d9.le.trans (by linarith)
  have hi := log_step (one_div_nonneg.mpr hx'.le)
  have he : log (x+1) = log x+log (1+1/x) := by
    rw [← log_mul hx'.ne' (by positivity)]
    congr 1
    field_simp
  have h := six_algebra hx' hL
  rw [he]
  refine ⟨h.1.trans ?_,le_trans ?_ h.2⟩
  · unfold sixLo
    gcongr <;> exact hi.1
  unfold sixHi sixLo
  gcongr <;> exact hi.2

end HawkingRadiation.Finite.Precision
