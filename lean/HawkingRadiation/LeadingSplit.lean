import HawkingRadiation.LeadingTrial

/-!
# Resolvent splitting theorem for an actual exterior

Only the true diagonal needs a decaying-wave representation. The free
and slab comparisons and the complete monotonicity of the time delays
follow from the ODE on finite intervals and removal of the leads.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat Heat.Slab
open HawkingRadiation.Uniform.Weyl (Segment)

variable {a d B θ : ℝ} {v : ℝ → ℝ} {G : ℝ → ℝ → ℝ}

theorem split (ha : 0 < a) (hd : a ≤ d) (hB : 0 < B) (hd' : d ≤ B/2)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hc : ContinuousOn v (Ici a))
    (hv : ∀ r ∈ Ici a, 1 ≤ v r) (hw : ∀ r ∈ Ici d, trial B θ r ≤ v r)
    (hg : TrueDiagonal a v G) :
    ∃ M, Split a d B θ (phi a v) G (joined a d v M) M := by
  let b := fun n : ℕ => 8*B + n
  have hb (n : ℕ) : 8*B ≤ b n := le_add_of_nonneg_right (by positivity)
  have ht : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hm : Monotone b := by
    intro i j hij
    exact add_le_add_right (by exact_mod_cast hij) _
  have hs : Segment a d v := ⟨ha,hd,hc.mono Icc_subset_Ici_self,
    fun r hr => zero_le_one.trans (hv r hr.1.le)⟩
  have hp := ha.trans_le hd
  have hv' (r : ℝ) (hr : r ∈ Icc a d) : 0 ≤ v r := zero_le_one.trans (hv r hr.1)
  choose U Q V P hU hV hgap using fun n =>
    finite_comparison hp (show d ≤ b n by linarith [hb n])
      (trial_cont B θ).continuousOn (hc.mono (Ici_subset_Ici.mpr hd))
      (fun r _ => zero_le_one.trans (trial_ge B hθ.1 r)) hw
  obtain ⟨M,hM⟩ := finite_limit ht hm hU
  have model := model_limit hp hB hd' hθ hb ht hU hM
  have ht' (x : ℝ) (hx : 0 < x) := joined_true_limit hs hg ht hV hx
  have hm' (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n => joined a d v (U n d) x) atTop (𝓝 (joined a d v M x)) := by
    have hl := (load_bernstein hs (right_mem_Icc.mpr hd)).1 x hx
    have hu : 0 ≤ M x := ge_of_tendsto (hM x hx) (Eventually.of_forall fun n =>
      ((hU n x hx).field_pos (left_mem_Icc.mpr (hU n x hx).order)).le)
    exact (hM x hx).div (((hM x hx).const_mul (load a v d x)).const_add 1) (by positivity)
  have hdiag : CM (G d) := CM.limit (F := fun n => joined a d v (V n d))
    (Eventually.of_forall fun n => joined_cm hs (hV n)) ht'
  refine ⟨M,fun _ _ => phi_start _ _ _,fun _ hr => subtracted_cm hs hg hv' hr,?_,
    hdiag,delay_cm hs,
    CM.limit (F := fun n => joined a d v (U n d))
      (Eventually.of_forall fun n => joined_cm hs (hU n)) hm',?_,
    model.larger,model.gain,model.upper,model.highBound,?_⟩
  · intro x hx
    apply le_of_tendsto (ht' x hx)
    refine Eventually.of_forall fun n => ?_
    have hl := (load_bernstein hs (right_mem_Icc.mpr hd)).1 x hx
    have hu : 0 < V n d x := (hV n x hx).field_pos (left_mem_Icc.mpr (hV n x hx).order)
    exact (div_le_self hu.le (le_add_of_nonneg_right (mul_nonneg hl hu.le))).trans
      (hV n x hx).wall_le
  · apply CM.limit (p := atTop) (F := fun n y => delay (phi a v) d y * joined a d v (V n d) y -
        delay (phi a v) d y * joined a d v (U n d) y)
      (Eventually.of_forall fun n => joined_gap hs hv' (hU n) (hV n) (hgap n))
    intro x hx
    rw [residual,phi_start]
    exact ((ht' x hx).const_mul (delay (phi a v) d x)).sub
      ((hm' x hx).const_mul (delay (phi a v) d x))
  · intro r hr
    exact (ratio_cm hs hr).mul hdiag

end HawkingRadiation.Leading
