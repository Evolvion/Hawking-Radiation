import HawkingRadiation.HarmonicOuterFields

/-! # Error bounds for the static Schwarzschild solution -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.OuterEnd

variable {x r : ℝ}

def fluxError (x : ℝ) := flux x + x^3/3 + muStar*x^2/2
def fieldError (x : ℝ) := field x + x^2/6 + 5*muStar*x/6

private theorem dom {f g f' g' : ℝ → ℝ} (hf : ∀ x, 12 ≤ x → HasDerivAt f (f' x) x)
    (hg : ∀ x, 12 ≤ x → HasDerivAt g (g' x) x)
    (hd : ∀ x, 12 ≤ x → |f' x| ≤ g' x) (h : |f 12| ≤ g 12) (hr : 12 ≤ r) :
    |f r| ≤ g r := by
  have hn {p q : ℝ → ℝ} (hp : ∀ x, 12 ≤ x → HasDerivAt p (q x) x)
      (hq : ∀ x, 12 ≤ x → 0 ≤ q x) : p 12 ≤ p r := by
    have hc : ContinuousOn p (Ici 12) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f':=q) (convex_Ici _) hc
      (fun x hx => (hp x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hq x (interior_subset hx))
    exact hm (show (12:ℝ) ∈ Ici 12 by simp) hr hr
  have hu := hn (p:=fun x => g x - f x) (q:=fun x => g' x-f' x)
    (fun x hx => (hg x hx).fun_sub (hf x hx)) (fun x hx => sub_nonneg.mpr (abs_le.mp (hd x hx)).2)
  have hl := hn (p:=fun x => g x + f x) (q:=fun x => g' x+f' x)
    (fun x hx => (hg x hx).fun_add (hf x hx)) (fun x hx => by linarith [(abs_le.mp (hd x hx)).1])
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem error_flux_deriv (hx : 12 ≤ x) :
    HasDerivAt fluxError (-(muStar^2)/speed x) x := by
  have hl : 6 < x := by linarith
  have hp : 0 < x := by linarith
  have hs := positive hl
  refine (((flux_deriv hl).fun_add (((hasDerivAt_id' x).fun_pow 3).div_const 3)).fun_add
    ((((hasDerivAt_id' x).fun_pow 2).const_mul muStar).div_const 2)).congr_deriv ?_
  have hu : 0 < x-muStar := by linarith [muStar_lt_two]
  unfold speed Transfer.schwarzschild at hs ⊢
  field_simp
  ring

theorem error_flux_bound (hr : 12 ≤ r) : |fluxError r| ≤ 100*r := by
  have hm := muStar_pos
  have hu := muStar_lt_two
  refine dom (g:=fun x => 100*x) (g':=fun _ => 100)
    (f':=fun x => -(muStar^2)/speed x) (fun _ hx => error_flux_deriv hx)
    (fun x _ => by simpa using (hasDerivAt_id' x).const_mul 100) ?_ ?_ hr
  · intro x hx
    have hg := floor (show 6 < x by linarith)
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by linarith : 0 < speed x),
      div_le_iff₀ (by linarith : 0 < speed x)]
    nlinarith
  rw [fluxError,flux_zero,abs_le]
  constructor <;> linarith

theorem error_field_deriv (hx : 12 ≤ x) :
    HasDerivAt fieldError ((fluxError x-5*muStar^2*x/6)/(x^2*speed x)) x := by
  have hl : 6 < x := by linarith
  have hp : 0 < x := by linarith
  have hs := positive hl
  refine (((field_deriv hl).fun_add (((hasDerivAt_id' x).fun_pow 2).div_const 6)).fun_add
    (((hasDerivAt_id' x).const_mul (5*muStar)).div_const 6)).congr_deriv ?_
  unfold fluxError
  have hu : 0 < x-muStar := by linarith [muStar_lt_two]
  unfold speed Transfer.schwarzschild at hs ⊢
  field_simp
  ring

theorem error_field_bound (hr : 12 ≤ r) : |fieldError r| ≤ 500*√r := by
  have hm := muStar_pos
  have hu := muStar_lt_two
  refine dom (g:=fun x => 500*√x) (g':=fun x => 500*(1/(2*√x)))
    (f':=fun x => (fluxError x-5*muStar^2*x/6)/(x^2*speed x))
    (fun _ hx => error_field_deriv hx)
    (fun x hx => (hasDerivAt_sqrt (by linarith : x ≠ 0)).const_mul 500) ?_ ?_ hr
  · intro x hx
    have hg := floor (show 6 < x by linarith)
    have hp : 0 < x := by linarith
    have hs : 0 < speed x := by linarith
    have he : √x ≤ x := by nlinarith [sq_sqrt hp.le]
    have hm' : muStar^2 ≤ 4 := by nlinarith
    have hb : |fluxError x-5*muStar^2*x/6| ≤ 105*x := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity : 0 < 5*muStar^2*x/6)]
      nlinarith [error_flux_bound hx]
    rw [abs_div,abs_of_pos (by positivity : 0 < x^2*speed x)]
    refine (div_le_div_of_nonneg_right hb (by positivity)).trans ?_
    field_simp
    nlinarith
  rw [fieldError,field_zero,abs_le]
  have hw : 1 ≤ √(12:ℝ) := by norm_num
  constructor <;> linarith

theorem error_flux_limit :
    Tendsto (fun r => fluxError r/r^2) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq,sub_zero]
  have hh : Tendsto (fun r : ℝ => 100/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [eventually_ge_atTop 12] with x hx
  have hp : 0 < x := by linarith
  rw [abs_div,abs_of_pos (sq_pos_of_pos hp)]
  exact (div_le_div_of_nonneg_right (error_flux_bound hx) (sq_nonneg _)).trans_eq (by field_simp)

theorem error_field_limit :
    Tendsto (fun r => fieldError r/r) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq,sub_zero]
  have hh : Tendsto (fun r : ℝ => 500/√r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [eventually_ge_atTop 12] with x hx
  have hp : 0 < x := by linarith
  rw [abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (error_field_bound hx) hp.le).trans_eq
    (by field_simp; nlinarith [sq_sqrt hp.le])

end HawkingRadiation.ReferenceWave.OuterEnd
