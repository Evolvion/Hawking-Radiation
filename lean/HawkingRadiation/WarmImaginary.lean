import HawkingRadiation.WarmSigned

/-! Continuity under smoothing of a constant panel at imaginary frequency.
The negative diagonal contribution to the energy derivative is kept with
its sign. -/
noncomputable section
namespace HawkingRadiation.Uniform.Warm
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
open Stair (State A B dA dB tile tile_cont tile_converges tile_bounds)

def rate (v k : ℝ) : ℂ := -2*k*v

def step (v l r k : ℝ) (u : State) : State :=
  (A (rate v k) l u r,B (rate v k) l u r)

variable {a b l r v k : ℝ} {u : State}

lemma rate_ne (hv : 0 < v) (hk : 0 < k) : rate v k ≠ 0 := by
  simp [rate,hv.ne',hk.ne']

def error (p : LeadFlow a b (I*k)) (v l : ℝ) (u : State) (r : ℝ) :=
  (‖p.a r - A (rate v k) l u r‖^2 + ‖p.b r - B (rate v k) l u r‖^2)/r^2

private lemma nsq {u : ℝ → ℂ} {z : ℂ} (h : HasDerivAt u z r) :
    HasDerivAt (fun t => ‖u t‖^2) (2*((u r).re*z.re+(u r).im*z.im)) r := by
  have hr : HasDerivAt (fun t => (u t).re) z.re r := reCLM.hasFDerivAt.comp_hasDerivAt r h
  have hi : HasDerivAt (fun t => (u t).im) z.im r := imCLM.hasFDerivAt.comp_hasDerivAt r h
  simp_rw [← normSq_eq_norm_sq,normSq_apply]
  refine ((hr.mul hr).add (hi.mul hi)).congr_deriv ?_
  ring

lemma bound_b (hk : 0 < k) (p : LeadFlow a b (I*k)) (hr : r ∈ Icc a b) : ‖p.b r‖ ≤ b/a := by
  have hi : 0 ≤ (I*(k:ℂ)).im := by simp [hk.le]
  have hh := p.flux hi r hr
  have hx : ‖p.b r‖ ≤ ‖p.a r‖ := by nlinarith [norm_nonneg (p.a r)]
  exact hx.trans ((p.upper hi _ hr).trans (div_le_div_of_nonneg_right hr.2 p.left.le))

lemma derror (p : LeadFlow a b (I*k)) (hv : 0 < v) (hk : 0 < k)
    (hl : 0 < l) (u : State) (hr : r ∈ Ioo a b) :
    ∃ d, HasDerivAt (error p v l u) d r ∧
      d ≤ 4*k*(v-p.v r)*(conj (p.b r) * (p.b r - B (rate v k) l u r)).re/r^2 := by
  have hp := p.left.trans hr.1
  let U := p.a r-A (rate v k) l u r
  let V := p.b r-B (rate v k) l u r
  have hd := (nsq ((p.da r hr).fun_sub (dA (rate_ne hv hk) hl u hp))).add
    (nsq ((p.db r hr).fun_sub (dB (rate_ne hv hk) hl u hp)))
  refine ⟨_,hd.fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_pos hp _).ne',?_⟩
  have hh := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sq_nonneg ‖U-V‖)) (pow_pos hp 3).le
  have hx := div_nonneg (mul_nonneg (by positivity : 0 ≤ 4*k*v)
    (sq_nonneg ‖V‖)) (sq_nonneg r)
  refine le_of_sub_nonneg (le_trans (add_nonneg hh hx) (le_of_eq ?_))
  simp only [← normSq_eq_norm_sq,normSq_apply]
  simp only [U,V,Pi.add_apply,rate,neg_re,neg_im,sub_re,sub_im,add_re,add_im,mul_re,mul_im,I_re,I_im,
    re_ofNat,im_ofNat,ofReal_re,ofReal_im,div_ofReal_re,div_ofReal_im,conj_re,conj_im,
    Nat.reduceSub,Nat.cast_ofNat,pow_one]
  field_simp
  ring


lemma control (hl : 1 < l) (hlr : l ≤ r) (ha : a ≤ l) (hb : r ≤ b)
    (hv : 0 < v) (hk : 0 < k) (u : State) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ p : LeadFlow a b (I*k), EqOn p.v (tile v l r n) (Ioo l r) →
      error p v l u r ≤ error p v l u l + C * ∫ s in l..r, v-tile v l r n s := by
  have hp := zero_lt_one.trans hl
  have hc : ContinuousOn (B (rate v k) l u) (Icc l r) :=
    fun _ hs => (dB (rate_ne hv hk) hp u (hp.trans_le hs.1)).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (A (rate v k) l u) (Icc l r) :=
    fun _ hs => (dA (rate_ne hv hk) hp u (hp.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM₀ := (norm_nonneg _).trans (hM _ (left_mem_Icc.mpr hlr))
  let C := 4*k*(b/a*(b/a+M))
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
    exact (div_le_self (by positivity) (one_le_pow₀ (hl.le.trans hs'.1))).trans_eq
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


lemma step_limit (hl : 1 < l) (hlr : l ≤ r) (ha : a ≤ l) (hb : r ≤ b)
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
  have hb' := (zero_lt_one.trans hl).trans_le hlr
  have h₁ := (h₀.mul_const (r^2)).sqrt
  simp only [error,div_mul_cancel₀ _ (pow_pos hb' 2).ne',zero_mul,Real.sqrt_zero] at h₁
  apply Tendsto.prodMk_nhds
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) h₁
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))) h₁

end HawkingRadiation.Uniform.Warm
