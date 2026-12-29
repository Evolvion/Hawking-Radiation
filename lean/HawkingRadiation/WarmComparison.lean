import HawkingRadiation.WarmTail
import HawkingRadiation.WarmExterior

/-! # The finite staircase criterion for physical luminosity

The only comparison cost here is an ordinary real integral of the exact
finite product and the explicit outgoing tail. No smooth approximants,
truncated leads, limits, or functions of the unknown exterior appear
among the inputs to the numerical inequality.
-/
noncomputable section
namespace HawkingRadiation.Uniform.Stair
open Set Filter MeasureTheory Real
open scoped Topology

variable {l r v k x y s : ℝ} {F : ℝ → State} {e : Exterior}

def terminal (x l : ℝ) (F : ℝ → State) (k : ℝ) : State :=
  (outgoing (x/(4*π)) l k (F k),0)

def testCost (s x l : ℝ) (F : ℝ → State) := integralLoss s (terminal x l F)

private lemma terminal_log (hl : 1 < l) (hv : 0 < v) (hk : 0 < k)
    {w : ℝ} (hw : w ∈ Icc 1 (3*l+3/(v*k))) :
    |log w| ≤ log (3*l+3/v)+|log k| := by
  have hp := zero_lt_one.trans hl
  have hw' := zero_lt_one.trans_le hw.1
  rw [abs_of_nonneg (log_nonneg hw.1)]
  rcases le_total 1 k with h|h
  · have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) hv
      (le_mul_of_one_le_right hv.le h)
    exact (log_le_log hw' (hw.2.trans (add_le_add_right hh _))).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · rw [abs_of_nonpos (log_nonpos hk.le h),← sub_eq_add_neg,← log_div (by positivity) hk.ne']
    apply log_le_log hw' (hw.2.trans ?_)
    field_simp
    linarith [mul_le_of_le_one_right (mul_pos hp hv).le h]

private lemma dominated (hs : 0 < s) {C : ℝ} :
    IntegrableOn (fun k => 2*gauss s k*(C+|log k|)) (Ioi 0) := by
  have hi : IntegrableOn (fun k => gauss s k * log k) (Ioi 0) := by
    refine ((gauss_log_integrable hs).add ((gauss_integrable hs).mul_const (log s))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simp only [Pi.add_apply,log_div (show 0 < k from hk).ne' hs.ne']
    ring
  refine ((((gauss_integrable hs).mul_const C).add hi.norm).const_mul 2).congr
    (.of_forall fun k => ?_)
  simp only [Pi.add_apply,norm_mul,abs_of_nonneg (show 0 ≤ gauss s k from (exp_pos _).le),
    Real.norm_eq_abs]
  ring

private lemma tail_convergence (hx : 0 < x) (hs : 0 < s) (h : Plan x l F)
    {L R : ℕ → ℝ} {U : ℕ → ℝ → State}
    (hL : ∀ n, 1 < L n) (hR : ∀ n, l < R n) (ht : Tendsto R atTop atTop)
    (hu : ∀ n, Cascade x (L n) l (U n))
    (hf : ∀ k > 0, Tendsto (fun n => U n k) atTop (𝓝 (F k))) :
    let G (n : ℕ) (k : ℝ) := step (x/(4*π)) l (R n) k (U n k)
    (∀ n, Cascade x (L n) (R n) (G n)) ∧
    IntegrableOn (loss s (terminal x l F)) (Ioi 0) ∧
    Tendsto (fun n => integralLoss s (G n)) atTop (𝓝 (testCost s x l F)) := by
  let v := x/(4*π)
  let G (n : ℕ) (k : ℝ) := step v l (R n) k (U n k)
  have hv : 0 < v := by unfold v; positivity
  have hp := zero_lt_one.trans h.order
  have hg (n : ℕ) : Cascade x (L n) (R n) (G n) :=
    .next (hu n) (hR n) hv (fun _ hw => tail_le hx (h.order.trans hw.1))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g (k : ℝ) := 2*gauss s k*(log (3*l+3/v)+|log k|)
  have hi (n : ℕ) := (loss_integrable hx hs (hg n) (hL n)).1
  have hb (n : ℕ) : ∀ᵐ k ∂μ, ‖loss s (G n) k‖ ≤ g k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hu' := (transfer_bound hx (hu n) (hL n) hk).2.trans (div_le_self hp.le (hL n).le)
    have hh := flat_step_bound h.order (hR n).le hv hk hu' (transfer_bound_b hx (hu n) (hL n) hk)
    have hw := (transfer_bound hx (hg n) (hL n) hk).1
    rw [loss,norm_mul,Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (show 0 ≤ gauss s k from (exp_pos _).le)),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (terminal_log h.order hv hk ⟨hw,hh⟩)
      (mul_nonneg (by norm_num) (exp_pos _).le)
  have hl : ∀ᵐ k ∂μ, Tendsto (fun n => loss s (G n) k) atTop (𝓝 (loss s (terminal x l F) k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hh := (outgoing_limit h.order hv hk ht (hf k hk)).norm
    have hn := ge_of_tendsto hh (.of_forall fun n => (transfer_bound hx (hg n) (hL n) hk).1)
    exact (hh.log (zero_lt_one.trans_le hn).ne').const_mul _
  have hg' : Integrable g μ := dominated hs
  refine ⟨hg,hg'.mono' (aestronglyMeasurable_of_tendsto_ae _ hi hl) ?_,
    tendsto_integral_of_dominated_convergence g hi hg' hb hl⟩
  filter_upwards [hl,ae_all_iff.mpr hb] with k hk hk'
  exact le_of_tendsto hk.norm (.of_forall hk')

theorem Plan.certificate (h : Plan x l F) (hx : 0 < x) (hs : 0 < s) :
    IntegrableOn (loss s (terminal x l F)) (Ioi 0) ∧
    ∀ y : ℝ, W s*y/8 < threshold s (y/(4*π)) - testCost s x l F →
    ∀ e : Exterior, e.τ ∈ Icc x y → 1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  obtain ⟨L,U,hL,ha,hu,hf⟩ := h.truncate
  let R (n : ℕ) := l+(n+1:ℝ)
  have hR (n : ℕ) : l < R n := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ l
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨hg,hi,hlim⟩ := tail_convergence hx hs h hL hR ht hu hf
  refine ⟨hi,?_⟩
  intro y hgap e hτ
  obtain ⟨C,hC,hC'⟩ := exists_between (show testCost s x l F < threshold s (y/(4*π))-W s*y/8 by linarith)
  have hn : 0 ≤ testCost s x l F := by
    refine ge_of_tendsto hlim (.of_forall fun n => setIntegral_nonneg measurableSet_Ioi ?_)
    intro k hk
    exact mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le)
      (log_nonneg (transfer_bound hx (hg n) (hL n) hk).1)
  exact interval hs (hn.trans hC.le) hx hτ hL ha ht hg
    (hlim.eventually_le_const hC).frequently (by linarith)

end HawkingRadiation.Uniform.Stair
