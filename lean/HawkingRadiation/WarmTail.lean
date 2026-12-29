import HawkingRadiation.WarmStaircase

/-! # The constant exterior tail

At real frequency, the oscillatory contribution in the terminal forward
amplitude is O(1/r). Uniform logarithmic domination permits taking the
infinite tail inside the Gaussian average.
-/
noncomputable section
namespace HawkingRadiation.Uniform.Stair
open Set Filter MeasureTheory Complex
open scoped Topology

variable {l r v k x a : ℝ} {u : State} {F : ℝ → State}

def outgoing (v l k : ℝ) (u : State) :=
  u.1 + I*(u.1+u.2)/(2*k*v*l)

lemma flat_phase (v k l r : ℝ) : ‖E (rate v k) l r‖ = 1 := by
  rw [E,norm_exp]
  simp [rate]

lemma flat_step_bound (hl : 1 < l) (hr : l ≤ r) (hv : 0 < v) (hk : 0 < k)
    (hu : ‖u.1‖ ≤ l) (hu' : ‖u.2‖ ≤ l) :
    ‖(step v l r k u).1‖ ≤ 3*l + 3/(v*k) := by
  let z := rate v k
  have hp := zero_lt_one.trans hl
  have hr' := hp.trans_le hr
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (rate_ne hv hk)
  have he : ‖E z l r-1‖ ≤ 2*‖z*(r-l)‖ := by
    rcases le_total ‖z*(r-l)‖ 1 with h|h
    · exact norm_exp_sub_one_le h
    · refine (norm_sub_le _ _).trans ?_
      rw [flat_phase,norm_one]
      linarith
  have hh : ‖z*(r-l)‖ = ‖z‖*(r-l) := by
    rw [norm_mul,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr)]
  rw [hh] at he
  have h₁ : ‖E z l r-1-z*(r-l)‖ ≤ 3*‖z‖*r := by
    refine (norm_sub_le _ _).trans ?_
    rw [hh]
    linarith [mul_nonneg hz.le hp.le]
  have h₂ : ‖u.1+u.2‖ ≤ 2*l := (norm_add_le _ _).trans (by linarith)
  have h₃ : ‖N z l u r‖ ≤ 6*r/‖z‖ + 2*r*l := by
    unfold N
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_div,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hp]
      refine (mul_le_mul (div_le_div_of_nonneg_right h₁ (by positivity)) h₂
        (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
      norm_num
    · rw [norm_mul,norm_div]
      have hp' : ‖E z l r-1‖ ≤ 2*‖z‖*r := he.trans
        (by linarith [mul_nonneg hz.le hp.le])
      refine (mul_le_mul (div_le_div_of_nonneg_right hp' hz.le) hu'
        (norm_nonneg _) (by positivity)).trans_eq ?_
      field_simp
  have ht : ‖z‖ = 2*k*v := by
    simp [z,rate,abs_of_pos hk,abs_of_pos hv]
  change ‖u.1 + N z l u r / r‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr']
  refine (add_le_add hu (div_le_div_of_nonneg_right h₃ hr'.le)).trans_eq ?_
  rw [ht]
  field_simp
  ring

lemma oscillating {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (v k l : ℝ) :
    Tendsto (fun n => (E (rate v k) l (R n)-1)/(R n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (tendsto_const_nhds (x := (2:ℝ))).div_atTop hR
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hn]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (by rw [flat_phase,norm_one]; norm_num)) hn.le

lemma outgoing_limit (hl : 1 < l) (hv : 0 < v) (hk : 0 < k)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {U : ℕ → State} (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => (step v l (R n) k (U n)).1) atTop (𝓝 (outgoing v l k u)) := by
  let z := rate v k
  have hz : z ≠ 0 := rate_ne hv hk
  have hl' := ofReal_ne_zero.mpr (zero_lt_one.trans hl).ne'
  have he := oscillating hR v k l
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
    ring_nf
    simp [I_sq]
    ring
  rw [hid] at hd
  refine hd.congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with n hn'
  have hr := ofReal_ne_zero.mpr hn'.ne'
  simp only [step,A,N,z,ofReal_div]
  field_simp

lemma transfer_bound_b (hx : 0 < x) (h : Cascade x a l F) (ha : 1 < a) (hk : 0 < k) :
    ‖(F k).2‖ ≤ l := by
  obtain ⟨p,_,hh⟩ := state_approximants hx h ha
  have hp := hh k hk
  have hb (n : ℕ) := bound_b ((p n).wave k) (right_mem_Icc.mpr h.order)
  exact (le_of_tendsto hp.snd_nhds.norm (.of_forall hb)).trans
    (div_le_self (zero_lt_one.trans (ha.trans_le h.order)).le ha.le)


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

lemma tail_le (hx : 0 < x) (hr : 1 < r) : x/(4*Real.pi) ≤ density x r := by
  have hp := profile_pos hx hr
  have hh : profile x r ≤ 1 := (min_le_left _ _).trans (sub_le_self _
    (one_div_nonneg.mpr (zero_lt_one.trans hr).le))
  rw [density,le_div_iff₀ hp]
  exact mul_le_of_le_one_right (by positivity) hh

end HawkingRadiation.Uniform.Stair
