import HawkingRadiation.WarmPanel

/-!
# Gaussian comparison for actual staircase transfers

The solved segments use continuous densities. A staircase has jumps.
Each panel is therefore approached by continuous densities from below,
with zero values at the corners. The real transfer limit is the exact
finite matrix product, and the log integral converges by domination.
-/
noncomputable section
namespace HawkingRadiation.Uniform.Stair
open Set Filter MeasureTheory Real
open scoped Topology

/-- Step data and the exact matrix recurrence, in horizon units. -/
inductive Cascade (x a : ℝ) : ℝ → (ℝ → State) → Prop
  | start : Cascade x a a (fun _ => (1,0))
  | next {l r v : ℝ} {F : ℝ → State} :
      Cascade x a l F → l < r → 0 < v → (∀ s ∈ Ioo l r, v ≤ density x s) →
      Cascade x a r (fun k => step v l r k (F k))

variable {a b x y s C : ℝ} {F : ℝ → State}

lemma Cascade.order (h : Cascade x a b F) : a ≤ b := by
  induction h with
  | start => exact le_rfl
  | next _ h _ _ ih => exact ih.trans h.le

private structure Approximation (x a b : ℝ) (F : ℝ → State) (w : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous (w n)
  last : ∀ n, w n b = 0
  bounds : ∀ n, ∀ t ∈ Ioo a b, w n t ∈ Icc 0 (density x t)
  converge : ∀ {d : ℝ}, b ≤ d → ∀ {k : ℝ}, 0 < k → ∀ p : ℕ → LeadFlow a d (k:ℂ),
    (∀ n, EqOn (p n).v (w n) (Ioo a b)) →
    Tendsto (fun n => ((p n).a b,(p n).b b)) atTop (𝓝 (F k))

private lemma smooth (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) :
    ∃ w, Approximation x a b F w := by
  induction h with
  | start =>
    refine ⟨fun _ _ => 0,fun _ => continuous_const,fun _ => rfl,?_,?_⟩
    · simp
    · intro d _ k _ p _
      simp only [LeadFlow.a₀,LeadFlow.b₀]
      exact tendsto_const_nhds
  | @next l r v f h hl hv hd ih =>
    obtain ⟨w,hw⟩ := ih
    let u (n : ℕ) (t : ℝ) := if t ≤ l then w n t else tile v l r n t
    have hu (n : ℕ) : tile v l r n l = 0 := by
      simp only [tile,sub_self,min_eq_left (sub_nonneg.mpr hl.le),mul_zero,min_eq_right hv.le]
    refine ⟨u,?_,?_,?_,?_⟩
    · intro n
      refine Continuous.if_le (hw.cont n) (tile_cont v l r n)
        continuous_id continuous_const ?_
      intro t ht
      change t = l at ht
      rw [ht,hw.last,hu]
    · intro n
      rw [show u n r = tile v l r n r from ite_eq_right hl.not_ge]
      simp only [tile,sub_self,min_eq_right (sub_nonneg.mpr hl.le),mul_zero,min_eq_right hv.le]
    · intro n t ht
      by_cases hh : t ≤ l
      · rw [show u n t = w n t from ite_eq_left hh]
        rcases hh.eq_or_lt with rfl|hh
        · rw [hw.last]
          exact ⟨le_rfl,div_nonneg (by positivity) (profile_pos hx (ha.trans ht.1)).le⟩
        · exact hw.bounds n t ⟨ht.1,hh⟩
      · have ht' : t ∈ Ioo l r := ⟨lt_of_not_ge hh,ht.2⟩
        rw [show u n t = tile v l r n t from ite_eq_right hh]
        have ht'' := tile_bounds hv (Ioo_subset_Icc_self ht') n
        exact ⟨ht''.1,ht''.2.trans (hd t ht')⟩
    · intro d hr k hk p hp
      refine step_limit (ha.trans_le h.order) hl.le h.order hr hv hk (p := p) ?_
        (hw.converge (hl.le.trans hr) hk p ?_)
      · intro n t ht
        rw [hp n (show t ∈ Ioo a r from ⟨h.order.trans_lt ht.1,ht.2⟩)]
        exact ite_eq_right ht.1.not_ge
      · intro n t ht
        rw [hp n (show t ∈ Ioo a r from ⟨ht.1,ht.2.trans hl⟩)]
        exact ite_eq_left ht.2.le

lemma state_approximants (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) :
    ∃ p : ℕ → Segment a b, (∀ n t, t ∈ Ioo a b → (p n).v t ≤ density x t) ∧
      ∀ k : ℝ, 0 < k → Tendsto (fun n => (((p n).wave k).a b,((p n).wave k).b b)) atTop (𝓝 (F k)) := by
  obtain ⟨w,hw⟩ := smooth hx h ha
  have hc (n : ℕ) : ContinuousOn (w n) (Icc a b) := (hw.cont n).continuousOn
  choose wave hv using fun n => finite_wave (zero_lt_one.trans ha) h.order (w n)
    (hc n) (fun _ hr => (hw.bounds n _ hr).1)
  have hV (n : ℕ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Ioo a b, w n t ≤ V := by
    obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc n)
    refine ⟨V,(norm_nonneg _).trans (hV _ (left_mem_Icc.mpr h.order)),?_⟩
    intro t ht
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hV t (Ioo_subset_Icc_self ht))
  refine ⟨fun n => ⟨w n,wave n,hv n,hV n⟩,fun n t ht => (hw.bounds n t ht).2,?_⟩
  intro k hk
  exact (hw.converge le_rfl hk (fun n => wave n k)
    (fun n => by rw [hv]; exact eqOn_refl _ _))


lemma approximants (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) :
    ∃ p : ℕ → Segment a b, (∀ n t, t ∈ Ioo a b → (p n).v t ≤ density x t) ∧
      ∀ k : ℝ, 0 < k → Tendsto (fun n => (p n).A (k:ℂ)) atTop (𝓝 (F k).1) := by
  obtain ⟨p,hp,hh⟩ := state_approximants hx h ha
  exact ⟨p,hp,fun k hk => (hh k hk).fst_nhds⟩

def loss (s : ℝ) (F : ℝ → State) (k : ℝ) := 2*gauss s k*log ‖(F k).1‖
def integralLoss (s : ℝ) (F : ℝ → State) := ∫ k in Ioi 0, loss s F k

lemma transfer_bound (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) {k : ℝ} (hk : 0 < k) :
    ‖(F k).1‖ ∈ Icc 1 (b/a) := by
  obtain ⟨p,_,hp⟩ := approximants hx h ha
  exact ⟨ge_of_tendsto (hp k hk).norm (.of_forall fun n => (p n).bounded.lower k le_rfl),
    le_of_tendsto (hp k hk).norm (.of_forall fun n =>
      ((p n).wave k).upper le_rfl _ (right_mem_Icc.mpr h.order))⟩

private lemma panel_limit (hs : 0 < s) {p : ℕ → Segment a b}
    (hp : ∀ k : ℝ, 0 < k → Tendsto (fun n => (p n).A (k:ℂ)) atTop (𝓝 (F k).1)) :
    IntegrableOn (loss s F) (Ioi 0) ∧ Tendsto (fun n => cost s (probability (p n).A))
      atTop (𝓝 (integralLoss s F)) := by
  let f (n : ℕ) (k : ℝ) := 2*gauss s k*log ‖(p n).A k‖
  let g (k : ℝ) := (2*log (b/a))*gauss s k
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have he (n : ℕ) : cost s (probability (p n).A) = ∫ k in Ioi 0, f n k := by
    rw [cost,← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k _
    simp only [f,probability,one_div,log_inv,log_pow,Nat.cast_ofNat]
    ring
  have hm (n : ℕ) : AEStronglyMeasurable (f n) μ := by
    have hc := (p n).entire.continuous
    unfold f gauss
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hi : Integrable g μ := (gauss_integrable hs).const_mul _
  have hb (n : ℕ) : ∀ᵐ k ∂μ, ‖f n k‖ ≤ g k := by
    refine .of_forall fun k => ?_
    have ht := (p n).bounded.lower k le_rfl
    have hu : ‖(p n).A k‖ ≤ b/a :=
      ((p n).wave k).upper le_rfl _ (right_mem_Icc.mpr (p n).order)
    have h₀ : 0 < gauss s k := exp_pos _
    unfold f g
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg ht)),mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_le_log (zero_lt_one.trans_le ht) hu) (by norm_num)) h₀.le
  have hl : ∀ᵐ k ∂μ, Tendsto (fun n => f n k) atTop (𝓝 (loss s F k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have ht : 1 ≤ ‖(F k).1‖ := ge_of_tendsto (hp k hk).norm
      (.of_forall fun n => (p n).bounded.lower k le_rfl)
    exact ((hp k hk).norm.log (zero_lt_one.trans_le ht).ne').const_mul _
  simp_rw [he]
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,
    tendsto_integral_of_dominated_convergence g hm hi hb hl⟩
  filter_upwards [hl,ae_all_iff.mpr hb] with k hk hk'
  exact le_of_tendsto hk.norm (.of_forall hk')

theorem loss_integrable (hx : 0 < x) (hs : 0 < s) (h : Cascade x a b F) (ha : 1 < a) :
    IntegrableOn (loss s F) (Ioi 0) := by
  obtain ⟨_,_,hp⟩ := approximants hx h ha
  exact (panel_limit hs hp).1

lemma approximate_cost (hx : 0 < x) (hs : 0 < s) (h : Cascade x a b F)
    (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Segment a b, (∀ R ∈ Ioo a b, p.v R ≤ density x R) ∧
      cost s (probability p.A) ≤ integralLoss s F + ε := by
  obtain ⟨p,hp,hl⟩ := approximants hx h ha
  obtain ⟨n,hn⟩ := ((panel_limit hs hl).2.eventually_lt_const
    (lt_add_of_pos_right _ hε)).exists
  exact ⟨p n,hp n,hn.le⟩

theorem interval {e : Exterior} (hs : 0 < s) (hC : 0 ≤ C)
    (hx : 0 < x) (hτ : e.τ ∈ Icc x y) {l r : ℕ → ℝ} {G : ℕ → ℝ → State}
    (ha : ∀ n, 1 < l n) (ha' : Tendsto l atTop (𝓝 1)) (hb : Tendsto r atTop atTop)
    (h : ∀ n, Cascade x (l n) (r n) (G n))
    (hc : ∃ᶠ n in atTop, integralLoss s (G n) ≤ C)
    (hgap : W s*y/8 < threshold s (y/(4*π)) - C) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  let ε := (threshold s (y/(4*π)) - C - W s*y/8)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
  choose p hp hu using fun n => approximate_cost hx hs (h n) (ha n) hε
  refine gaussian_interval hs (add_nonneg hC hε.le) hx hτ ha ha' hb p hp
    (hc.mono fun n hn => (hu n).trans (add_le_add_left hn _)) ?_
  unfold ε
  linarith

end HawkingRadiation.Uniform.Stair
