import HawkingRadiation.WarmImaginary

/-! Simultaneous approximation on the eight Poisson poles. -/
noncomputable section
namespace HawkingRadiation.Uniform.Warm
open Set Filter MeasureTheory Complex
open scoped Topology
open Stair (State A B N E P tile tile_cont tile_bounds)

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
  converge : ∀ {d : ℝ}, b ≤ d → ∀ {k : ℝ}, 0 < k → ∀ p : ℕ → LeadFlow a d (I*k),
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
      ∀ k : ℝ, 0 < k → Tendsto (fun n => (((p n).wave (I*k)).a b,((p n).wave (I*k)).b b)) atTop (𝓝 (F k)) := by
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
  exact (hw.converge le_rfl hk (fun n => wave n (I*k))
    (fun n => by rw [hv]; exact eqOn_refl _ _))


lemma approximants (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) :
    ∃ p : ℕ → Segment a b, (∀ n t, t ∈ Ioo a b → (p n).v t ≤ density x t) ∧
      ∀ k : ℝ, 0 < k → Tendsto (fun n => (p n).A (I*k)) atTop (𝓝 (F k).1) := by
  obtain ⟨p,hp,hh⟩ := state_approximants hx h ha
  exact ⟨p,hp,fun k hk => (hh k hk).fst_nhds⟩


variable {l r v k : ℝ} {u : State}

def outgoing (v l k : ℝ) (u : State) :=
  u.1 + (u.1+u.2)/(2*k*v*l)

lemma oscillating {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hv : 0 < v) (hk : 0 < k) (l : ℝ) :
    Tendsto (fun n => (E (rate v k) l (R n)-1)/(R n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hR
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hR.eventually (eventually_gt_atTop 0),hR.eventually (eventually_ge_atTop l)] with n hn hl
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hn]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by
      rw [E,norm_exp,norm_one]
      have he : Real.exp ((rate v k*(↑(R n)-↑l)).re) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        simp only [rate,mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,neg_re,re_ofNat,
          im_ofNat,mul_zero,zero_mul,sub_zero,add_zero,neg_mul]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
      linarith)) hn.le

lemma outgoing_limit (hl : 1 < l) (hv : 0 < v) (hk : 0 < k)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {U : ℕ → State} (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => (step v l (R n) k (U n)).1) atTop (𝓝 (outgoing v l k u)) := by
  let z := rate v k
  have hz : z ≠ 0 := rate_ne hv hk
  have hl' := ofReal_ne_zero.mpr (zero_lt_one.trans hl).ne'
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
  simp only [step,A,N,z,ofReal_div]
  field_simp

lemma step_cont (hl : 0 < l) (hr : 0 < r) (hv : 0 < v) (hk : 0 < k)
    {L : ℕ → ℝ} (hL : Tendsto L atTop (𝓝 l)) {U : ℕ → State} (hU : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => step v (L n) r k (U n)) atTop (𝓝 (step v l r k u)) := by
  have hz := rate_ne hv hk
  have hl' := ofReal_ne_zero.mpr hl.ne'
  have hr' := ofReal_ne_zero.mpr hr.ne'
  have hc : ContinuousAt (fun p : ℝ × State => step v p.1 r k p.2) (l,u) := by
    unfold step A B N P E
    fun_prop (disch := simp [hz,hl.ne'])
  exact hc.tendsto.comp (hL.prodMk_nhds hU)

/-- Endpoints start at 1; each positive step density must underestimate
the optical density from the geometric envelope. -/
inductive Plan (x : ℝ) : ℝ → (ℝ → State) → Prop
  | first {r v : ℝ} :
      1 < r → 0 < v → (∀ t ∈ Ioo (1:ℝ) r, v ≤ density x t) →
      Plan x r (fun k => step v 1 r k (1,0))
  | next {l r v : ℝ} {F : ℝ → State} :
      Plan x l F → l < r → 0 < v → (∀ t ∈ Ioo l r, v ≤ density x t) →
      Plan x r (fun k => step v l r k (F k))

lemma Plan.order (h : Plan x l F) : 1 < l := by
  induction h with
  | first hr _ _ => exact hr
  | next _ h _ _ ih => exact ih.trans h

theorem Plan.truncate (h : Plan x l F) :
    ∃ (L : ℕ → ℝ) (U : ℕ → ℝ → State), (∀ n, 1 < L n) ∧ Tendsto L atTop (𝓝 1) ∧
      (∀ n, Cascade x (L n) l (U n)) ∧ ∀ k > 0, Tendsto (fun n => U n k) atTop (𝓝 (F k)) := by
  induction h with
  | @first r v hr hv hd =>
    let L (n : ℕ) := 1+((r-1)/2)*(1/(n+1:ℝ))
    have hL (n : ℕ) : 1 < L n := lt_add_of_pos_right _ (mul_pos (half_pos
      (sub_pos.mpr hr)) (by positivity))
    have hu (n : ℕ) : L n < r := by
      have hh := mul_le_of_le_one_right (half_pos (sub_pos.mpr hr)).le
        ((div_le_one (by positivity : 0 < (n+1:ℝ))).mpr (by simp : (1:ℝ) ≤ n+1))
      unfold L
      linarith
    have hl : Tendsto L atTop (𝓝 1) := by
      simpa only [mul_zero,add_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((r-1)/2)).const_add 1
    exact ⟨L,fun n k => step v (L n) r k (1,0),hL,hl,
      fun n => .next .start (hu n) hv (fun t ht => hd t ⟨(hL n).trans ht.1,ht.2⟩),
      fun k hk => step_cont zero_lt_one (zero_lt_one.trans hr) hv hk hl tendsto_const_nhds⟩
  | @next l r v f h hr hv hd ih =>
    obtain ⟨L,U,hL,hl,hU,hu⟩ := ih
    exact ⟨L,fun n k => step v l r k (U n k),hL,hl,
      fun n => .next (hU n) hr hv hd,fun k hk =>
        step_cont (zero_lt_one.trans h.order) (zero_lt_one.trans (h.order.trans hr))
          hv hk tendsto_const_nhds (hu k hk)⟩


end HawkingRadiation.Uniform.Warm
