import HawkingRadiation.WarmImaginaryLimit

/-! # Smoothing a finite positive staircase from an arbitrary positive radius
Use the left endpoint in place of one as a lower bound for the radius.
-/
noncomputable section
namespace HawkingRadiation.Uniform.ColdBox
open Warm Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
open Stair (State A B dA dB tile tile_cont tile_converges tile_bounds)

variable {a b l r v k : ℝ} {u : State}

lemma control (hl : 0 < l) (hlr : l ≤ r) (ha : a ≤ l) (hb : r ≤ b)
    (hv : 0 < v) (hk : 0 < k) (u : State) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ p : LeadFlow a b (I*k), EqOn p.v (tile v l r n) (Ioo l r) →
      error p v l u r ≤ error p v l u l + C * ∫ s in l..r, v-tile v l r n s := by
  have hp := hl
  have hc : ContinuousOn (B (rate v k) l u) (Icc l r) :=
    fun _ hs => (dB (rate_ne hv hk) hp u (hp.trans_le hs.1)).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (A (rate v k) l u) (Icc l r) :=
    fun _ hs => (dA (rate_ne hv hk) hp u (hp.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM₀ := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr hlr))
  let C := 4*k*(b/a*(b/a+M))/l^2
  refine ⟨C,?_⟩
  intro n p he
  let f (s : ℝ) := v-tile v l r n s
  let F (s : ℝ) := ∫ x in l..s, f x
  have cf : Continuous f := continuous_const.sub (tile_cont v l r n)
  have hF (s : ℝ) : HasDerivAt F (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  have hsub := Icc_subset_Icc ha hb
  have herr : ContinuousOn (error p v l u) (Icc l r) :=
    (((p.ca.mono hsub).sub hc').norm.pow 2 |>.add (((p.cb.mono hsub).sub hc).norm.pow 2)).div
      (continuousOn_id.pow 2) (fun _ hs => (pow_pos (hp.trans_le hs.1) _).ne')
  let H (s : ℝ) := error p v l u s - C * F s
  have hd (s : ℝ) (hs : s ∈ Ioo l r) : ∃ d, HasDerivAt H d s ∧ d ≤ 0 := by
    have hs' := Ioo_subset_Icc_self hs
    have hs₀ := hp.trans hs.1
    obtain ⟨d,hd,hu⟩ := derror p hv hk hp u (Ioo_subset_Ioo ha hb hs)
    refine ⟨_,hd.fun_sub ((hF s).const_mul C),sub_nonpos.mpr (hu.trans ?_)⟩
    rw [he hs]
    have hn := sub_nonneg.mpr (tile_bounds hv hs' n).2
    have ht := (re_le_norm (conj (p.b s)*(p.b s-B (rate v k) l u s))).trans
      (le_of_eq (norm_mul _ _))
    rw [norm_conj] at ht
    have hh := ht.trans (mul_le_mul (bound_b hk p (hsub hs'))
      ((norm_sub_le _ _).trans (add_le_add (bound_b hk p (hsub hs')) (hM s hs'))) (norm_nonneg _)
      (by have := p.left; have := (hp.trans_le hlr).trans_le hb; positivity))
    have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity : 0 ≤ 4*k) hn)
    refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans ?_
    have hb' := (hp.trans_le hlr).trans_le hb
    have ha' := p.left
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl.le hs'.1 2)).trans_eq
      (by unfold C f; ring)
  have hm : AntitoneOn H (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (herr.sub (continuousOn_const.mul cF.continuousOn))
    · rw [interior_Icc]
      exact fun _ hs => (hd _ hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,hh,hd'⟩ := hd _ hs
      exact hh.deriv.trans_le hd'
  have hh := hm (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  simp only [H,F,f,intervalIntegral.integral_same,mul_zero,sub_zero] at hh
  exact sub_le_iff_le_add.mp hh


lemma step_limit (hl : 0 < l) (hlr : l ≤ r) (ha : a ≤ l) (hb : r ≤ b)
    (hv : 0 < v) (hk : 0 < k) {p : ℕ → LeadFlow a b (I*k)}
    (he : ∀ n, EqOn (p n).v (tile v l r n) (Ioo l r))
    (hlim : Tendsto (fun n => ((p n).a l,(p n).b l)) atTop (𝓝 u)) :
    Tendsto (fun n => ((p n).a r,(p n).b r)) atTop (𝓝 (step v l r k u)) := by
  obtain ⟨C,hC⟩ := control hl hlr ha hb hv hk u
  have hh : Tendsto (fun n => error (p n) v l u l) atTop (𝓝 0) := by
    have hu := ((((hlim.fst_nhds.sub_const u.1).norm.pow 2).add
      ((hlim.snd_nhds.sub_const u.2).norm.pow 2)).div_const (l^2))
    simpa [error] using hu
  have ht := hh.add ((tile_converges hv hlr).const_mul C)
  rw [mul_zero,add_zero] at ht
  have h₀ : Tendsto (fun n => error (p n) v l u r) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by unfold error; positivity) (fun n => hC n _ (he n)) ht
  have hb' := (hl).trans_le hlr
  have h₁ := (h₀.mul_const (r^2)).sqrt
  simp only [error,div_mul_cancel₀ _ (pow_pos hb' 2).ne',zero_mul,Real.sqrt_zero] at h₁
  apply Tendsto.prodMk_nhds
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) h₁
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))) h₁

/-- Step data and the exact matrix recurrence, with an optical length bound. -/
inductive Cascade (x : ℝ → ℝ) (a : ℝ) : ℝ → (ℝ → State) → Prop
  | start : Cascade x a a (fun _ => (1,0))
  | next {l r v : ℝ} {F : ℝ → State} :
      Cascade x a l F → l < r → 0 < v → (∀ s ∈ Ioo l r, v ≤ x s) →
      Cascade x a r (fun k => step v l r k (F k))

variable {x : ℝ → ℝ} {F : ℝ → State}

lemma Cascade.order (h : Cascade x a b F) : a ≤ b := by
  induction h with
  | start => exact le_rfl
  | next _ h _ _ ih => exact ih.trans h.le

private structure Approximation (x : ℝ → ℝ) (a b : ℝ) (F : ℝ → State) (w : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous (w n)
  last : ∀ n, w n b = 0
  bounds : ∀ n, ∀ t ∈ Ioo a b, w n t ∈ Icc 0 (x t)
  converge : ∀ {d : ℝ}, b ≤ d → ∀ {k : ℝ}, 0 < k → ∀ p : ℕ → LeadFlow a d (I*k),
    (∀ n, EqOn (p n).v (w n) (Ioo a b)) →
    Tendsto (fun n => ((p n).a b,(p n).b b)) atTop (𝓝 (F k))

private lemma smooth (hx : ∀ t > a, 0 ≤ x t) (h : Cascade x a b F) (ha : 0 < a) :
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
          exact ⟨le_rfl,hx _ ht.1⟩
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

lemma state_approximants (hx : ∀ t > a, 0 ≤ x t) (h : Cascade x a b F) (ha : 0 < a) :
    ∃ p : ℕ → Segment a b, (∀ n t, t ∈ Ioo a b → (p n).v t ≤ x t) ∧
      ∀ k : ℝ, 0 < k → Tendsto (fun n => (((p n).wave (I*k)).a b,((p n).wave (I*k)).b b)) atTop (𝓝 (F k)) := by
  obtain ⟨w,hw⟩ := smooth hx h ha
  have hc (n : ℕ) : ContinuousOn (w n) (Icc a b) := (hw.cont n).continuousOn
  choose wave hv using fun n => finite_wave ha h.order (w n)
    (hc n) (fun _ hr => (hw.bounds n _ hr).1)
  have hV (n : ℕ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Ioo a b, w n t ≤ V := by
    obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc n)
    refine ⟨V,(norm_nonneg _).trans (hV _ (left_mem_Icc.mpr h.order)),?_⟩
    intro t ht
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hV t (Ioo_subset_Icc_self ht))
  refine ⟨fun n => ⟨w n,wave n,hv n,hV n⟩,fun n t ht => (hw.bounds n t ht).2,?_⟩
  intro k hk
  exact (hw.converge le_rfl hk (fun n => wave n (I*k))
    (fun n => by rw [hv]; exact eqOn_refl _ _))


lemma approximants (hx : ∀ t > a, 0 ≤ x t) (h : Cascade x a b F) (ha : 0 < a) :
    ∃ p : ℕ → Segment a b, (∀ n t, t ∈ Ioo a b → (p n).v t ≤ x t) ∧
      ∀ k : ℝ, 0 < k → Tendsto (fun n => (p n).A (I*k)) atTop (𝓝 (F k).1) := by
  obtain ⟨p,hp,hh⟩ := state_approximants hx h ha
  exact ⟨p,hp,fun k hk => (hh k hk).fst_nhds⟩


lemma outgoing_limit (hl : 0 < l) (hv : 0 < v) (hk : 0 < k)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {U : ℕ → State} (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => (step v l (R n) k (U n)).1) atTop (𝓝 (outgoing v l k u)) := by
  let z := rate v k
  have hz : z ≠ 0 := rate_ne hv hk
  have hl' := ofReal_ne_zero.mpr hl.ne'
  have he := oscillating hR hv hk l
  have hn := (tendsto_const_nhds (x := l)).div_atTop hR
  have ht := hn.ofReal
  rw [ofReal_zero] at ht
  have hd := hu.fst_nhds.add ((((he.sub ((ht.const_sub 1).const_mul z)).div_const (z^2*l)).mul
    (hu.fst_nhds.add hu.snd_nhds)).add ((he.div_const z).mul hu.snd_nhds))
  have hid : u.1 + ((0-z*(1-0))/(z^2*l)*(u.1+u.2) + 0/z*u.2) = outgoing v l k u := by
    unfold outgoing
    have hv' := ofReal_ne_zero.mpr hv.ne'
    have hk' := ofReal_ne_zero.mpr hk.ne'
    unfold z rate
    field_simp
    ring
  rw [hid] at hd
  refine hd.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn'
  have hr := ofReal_ne_zero.mpr hn'.ne'
  simp only [step,A,Stair.N,z,ofReal_div]
  field_simp


end HawkingRadiation.Uniform.ColdBox
