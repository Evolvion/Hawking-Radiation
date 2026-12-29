import HawkingRadiation.LeadingRight

/-!
# The free and slowed reference resolvents

Both reference media start at d. Convergence of the finite right leads
identifies the exact free value and gives simultaneous low-, high- and
all-energy estimates on the slowed trial.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat Heat.Slab

variable {a b d B θ x : ℝ} {w v : ℝ → ℝ}

theorem flat_decaying (hd : 0 < d) (hx : 0 < x) :
    ∃ U Q, Decaying d (fun _ => 1) U Q x ∧ U d = flat d x := by
  let z := sqrt x
  let A := 1+z*d
  let E := fun r => exp (-(z*(r-d)))
  let U := fun r => E r/(r*A)
  let Q := fun r => E r*(1+z*r)/A
  have hz : 0 < z := sqrt_pos.mpr hx
  have hA : 0 < A := by unfold A; positivity
  have hc : Continuous E := by unfold E; fun_prop
  have he (r : ℝ) : HasDerivAt E (-z*E r) r := by
    refine ((((hasDerivAt_id' r).sub_const d).const_mul z).neg.exp).congr_deriv ?_
    unfold E; simp only [Pi.neg_apply]; ring
  refine ⟨U,Q,⟨hd,hx,fun _ _ => zero_le_one,
    hc.continuousOn.div (continuousOn_id.mul continuousOn_const)
      (fun r hr => (mul_pos (hd.trans_le hr) hA).ne'),by unfold Q; fun_prop,?_,?_,?_,?_⟩,?_⟩
  · intro r hr
    have hr' := hd.trans hr
    apply ((he r).fun_div ((hasDerivAt_id' r).mul_const A)
      (mul_pos hr' hA).ne').congr_deriv
    unfold Q; field_simp; ring
  · intro r hr
    have hr' := hd.trans hr
    apply (((he r).fun_mul (((hasDerivAt_id' r).const_mul z).const_add 1)).div_const A
      ).congr_deriv
    unfold U
    field_simp
    have hh : z^2 = x := sq_sqrt hx.le
    linear_combination -(E r * r) * hh
  · unfold Q E
    rw [sub_self,mul_zero,neg_zero,exp_zero,one_mul]
    exact div_self hA.ne'
  · have hs : Tendsto (fun r : ℝ => -(z*(r-d))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((show Tendsto (fun r : ℝ => r-d) atTop atTop by
        simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id
      ).const_mul_atTop hz)
    exact (tendsto_exp_atBot.comp hs).div_atTop (tendsto_id.atTop_mul_const hA)
  · unfold U E A z
    simp [flat]

theorem finite_comparison (hd : 0 < d) (hb : d ≤ b)
    (hc : ContinuousOn v (Ici d)) (hc' : ContinuousOn w (Ici d))
    (hv : ∀ r ∈ Ici d, 0 ≤ v r) (hw : ∀ r ∈ Ici d, v r ≤ w r) :
    ∃ U Q V P, Family d b v U Q ∧ Family d b w V P ∧ CM (fun y => V d y - U d y) := by
  obtain ⟨U,Q,h⟩ := exists_path hd hb (hc.mono Icc_subset_Ici_self)
    ((hc'.sub hc).mono Icc_subset_Ici_self) (fun _ hr => hv _ hr.1)
    (fun _ hr => sub_nonneg.mpr (hw _ hr.1))
  refine ⟨U 0,Q 0,U 1,Q 1,?_,?_,h.order⟩
  · have hu := h.solutions 0 ⟨le_rfl,zero_le_one⟩
    unfold blend at hu; simpa using hu
  · have hu := h.solutions 1 ⟨zero_le_one,le_rfl⟩
    unfold blend at hu; simpa using hu

def trial (B θ r : ℝ) := 1+changeSpeed B θ r

theorem trial_cont (B θ : ℝ) : Continuous (trial B θ) := by
  unfold trial changeSpeed bump; fun_prop

theorem trial_ge (B : ℝ) (hθ : 0 ≤ θ) (r : ℝ) : 1 ≤ trial B θ r :=
  le_add_of_nonneg_right (mul_nonneg hθ (bump_bounds B r).1)

theorem trial_le (B : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) (r : ℝ) : trial B θ r ≤ 3 := by
  have he := (mul_le_of_le_one_right hθ.1 (bump_bounds B r).2).trans hθ.2
  unfold trial changeSpeed
  linarith only [he]

structure Model (d B θ : ℝ) (M : ℝ → ℝ) : Prop where
  larger : CM (fun x => M x - flat d x)
  gain : θ*amount B*(1/2) ≤ M (low B) - flat d (low B)
  upper : ∀ x, 0 < x → M x - flat d x ≤ θ*amount B
  highBound : M (high B) - flat d (high B) ≤ θ*amount B*(1/128)

theorem model_limit (hd : 0 < d) (hB : 0 < B) (hd' : d ≤ B/2) (hθ : θ ∈ Icc (0:ℝ) 1)
    {b : ℕ → ℝ} (hb : ∀ n, 8*B ≤ b n) (ht : Tendsto b atTop atTop)
    {V P : ℕ → ℝ → ℝ → ℝ} (h : ∀ n, Family d (b n) (trial B θ) (V n) (P n))
    {M : ℝ → ℝ} (hm : ∀ y, 0 < y → Tendsto (fun n => V n d y) atTop (𝓝 (M y))) :
    Model d B θ M := by
  choose U Q W T hu hw hc using fun n =>
    finite_comparison hd ((h n 1 zero_lt_one).order) (v := fun _ => 1)
      continuousOn_const (trial_cont B θ).continuousOn (fun _ _ => zero_le_one)
      (fun r _ => trial_ge B hθ.1 r)
  have he (n : ℕ) (y : ℝ) (hy : 0 < y) : W n d y = V n d y :=
    finite_unique (u := fun r => V n r y) (U := fun r => W n r y) (h n y hy) (hw n y hy)
  have hl (y : ℝ) (hy : 0 < y) : Tendsto (fun n => V n d y - U n d y)
      atTop (𝓝 (M y - flat d y)) := by
    obtain ⟨f,q,hf,he'⟩ := flat_decaying hd hy
    rw [← he']
    exact (hm _ hy).sub (hf.lead_limit (U := fun n r => U n r y) (Q := fun n r => Q n r y)
      ht (fun n => hu n y hy))
  have hs (y : ℝ) (hy : 0 < y) (n : ℕ) := finite_test hB hθ.1 (hu n y hy) (h n y hy)
    (fun _ _ => le_rfl) (fun r _ => trial_le B hθ r) hd' (hb n)
  refine ⟨CM.limit (F := fun n y => V n d y - U n d y)
    (Eventually.of_forall fun n => cm_congr (hc n) (fun y hy => by rw [he n y hy])) hl,
    ge_of_tendsto (hl _ (low_pos hB)) (Eventually.of_forall fun n =>
      (hs _ (low_pos hB) n).1 rfl),
    fun y hy => le_of_tendsto (hl _ hy) (Eventually.of_forall fun n => (hs _ hy n).2.1),
    le_of_tendsto (hl _ (high_pos hB)) (Eventually.of_forall fun n =>
      (hs _ (high_pos hB) n).2.2 rfl)⟩

end HawkingRadiation.Leading
