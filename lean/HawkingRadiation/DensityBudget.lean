import HawkingRadiation.DensityGeometry

/-! # Charging the radial primitive to the finite support error

The two kinks, in the clipped charge and in the damped positive part,
need no exceptional-set or differentiability assumptions. Both active
branches at a kink pass the lower slope test.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {F G : ℝ → ℝ} {a b d r k : ℝ}

private def Growth (F : ℝ → ℝ) (d r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] r, F r + (d-ε)*(s-r) < F s

private theorem growth (hd : HasDerivAt F d r) (hk : k ≤ d) : Growth F k r := by
  intro ε he
  filter_upwards [self_mem_nhdsWithin,
    (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE r)).eventually_const_lt
      (show k-ε < d by linarith)] with s hs h
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr (show r < s from hs))] at h
  linarith only [h]

private theorem branch (hc : ContinuousAt F r) (h : a ≤ F r)
    (hd : a = F r → Growth F d r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, a + (d-ε)*(s-r) < F s := by
  rcases h.eq_or_lt with h|h
  · rw [h]; exact hd h ε he
  have hh : ContinuousAt (fun s => a+(d-ε)*(s-r)) r := by fun_prop
  exact mem_nhdsWithin_of_mem_nhds
    (hh.eventually_lt hc (by simpa using h))

private theorem growth_min (hf : ContinuousAt F r) (hg : ContinuousAt G r)
    (hf' : F r ≤ G r → Growth F d r) (hg' : G r ≤ F r → Growth G d r) :
    Growth (fun s => min (F s) (G s)) d r := by
  intro ε he
  filter_upwards [branch hf (min_le_left (F r) (G r))
    (fun h => hf' (h ▸ min_le_right _ _)) he, branch hg (min_le_right (F r) (G r))
    (fun h => hg' (h ▸ min_le_left _ _)) he] with s h h'
  exact lt_min h h'

private theorem Growth.add (hf : Growth F d r) (hg : Growth G k r) :
    Growth (fun s => F s + G s) (d+k) r := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity), hg (ε/2) (by positivity)] with s h h'
  linarith only [h,h']

private theorem Growth.smul (hf : Growth F d r) (hk : 0 < k) :
    Growth (fun s => k * F s) (k*d) r := by
  intro ε he
  filter_upwards [hf (ε/k) (by positivity)] with s h
  have h' := mul_lt_mul_of_pos_left h hk
  field_simp at h'
  linarith only [h']

private theorem growth_compare (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    (hd : ∀ r ∈ Ico a b, ∃ d, 0 ≤ d ∧ Growth F d r) : F a ≤ F b := by
  apply Envelope.compare (p := fun _ => 0) (F := fun r _ => F r)
    (u := 0) hab (fun _ _ => le_rfl) _ _ ⟨le_rfl, le_rfl⟩ (fun _ _ => le_rfl)
  · exact hf.comp continuousOn_fst (show MapsTo (@Prod.fst ℝ ℝ)
      (Icc a b ×ˢ Icc (0:ℝ) 1) (Icc a b) from fun _ hz => hz.1)
  · intro r hr _ _ _ ε he
    obtain ⟨d,h,h'⟩ := hd r hr
    filter_upwards [self_mem_nhdsWithin,h' ε he] with s hs hs'
    exact ⟨0, ⟨le_rfl,le_rfl⟩, by
      linarith only [hs',mul_nonneg h (sub_nonneg.mpr (show r < s from hs).le)]⟩

variable {e : Exterior} {t η c : ℝ}

private theorem low_growth (e : Exterior) (hr : 1 < r) (hb : r ≤ 101/100) :
    Growth e.low (√(e.f r)*e.U r) r :=
  growth_min (e.dload hr).continuousAt (e.dcut hr).continuousAt
    (fun h => growth (e.dload hr) (e.load_active hr hb h))
    (fun h => growth (e.dcut hr) (e.cut_active hr h))

private theorem damp_growth (e : Exterior) (ht : 0 < t) (hc : 1 ≤ c) (hr : 1 < r) :
    Growth (fun u => -damp e t c u)
      (rate e t c r - root e t r * (4 * e.g r * e.U r) / e.Dcore r) r := by
  obtain ⟨z,hd,hz⟩ := draw e c ht hr
  have h : (fun u => -damp e t c u) = (fun u => min (-raw e t c u) 0) := by
    funext u
    rcases le_total (raw e t c u) 0 with hw|hw
    · simp [damp,max_eq_right hw,min_eq_right (neg_nonneg.mpr hw)]
    · simp [damp,max_eq_left hw,min_eq_left (neg_nonpos.mpr hw)]
  rw [h]
  apply growth_min hd.neg.continuousAt continuousAt_const
  · intro hu
    exact growth hd.neg (by linarith only [hz hc (neg_nonpos.mp hu)])
  · intro hu
    apply growth (hasDerivAt_const _ _)
    have h₀ : raw e t c r ≤ 0 := neg_nonneg.mp hu
    have hh := root_pos e ht hr
    have hd' := D_pos e hr
    have hg := e.g_nonneg hr.le
    have hx := e.U_nonneg hr
    rw [rate,damp,max_eq_right h₀]
    simp only [mul_zero,zero_div,zero_sub,neg_nonpos]
    positivity

/-- Budget on the full radial core. The parameter η is arbitrary. -/
theorem fund_budget (ht : 0 < t) (hτ : e.τ = 4*π*t)
    (ha : 0 < a) (hb : 1 < b) (hb' : b ≤ 101/100) (hA : a ≤ e.A b)
    (hc : b^6 ≤ c) (hη : 0 < η) :
    fund e t c b (101/100) ≤ 4/a^2 *
      (price η * (alpha e - e.A b) + η/t * (e.low (101/100) - e.low b)) := by
  let T (u : ℝ) := 4/a^2 * (price η * e.A u + η/t * e.low u) +
    (-damp e t c u + -fund e t c b u)
  have hc' : 1 ≤ c := (one_le_pow₀ hb.le).trans hc
  have hh : T b ≤ T (101/100) := by
    apply growth_compare hb'
    · intro u hu
      have hr := hb.trans_le hu.1
      have hw : ContinuousAt (damp e t c) u :=
        (draw e c ht hr).choose_spec.1.continuousAt.sup continuousAt_const
      have hl : ContinuousAt e.low u :=
        (e.dload hr).continuousAt.inf (e.dcut hr).continuousAt
      have hA' := (e.dA hr).continuousAt
      have hF := (dfund e c ht hr hb).continuousAt
      exact ((continuousAt_const.mul ((continuousAt_const.mul hA').add
        (continuousAt_const.mul hl))).add (hw.neg.add hF.neg)).continuousWithinAt
    · intro r hr
      have hr' := hb.trans_le hr.1
      have hg := growth (e.dA hr') le_rfl
      have hh := ((hg.smul (price_pos hη)).add
        ((low_growth e hr' hr.2.le).smul (div_pos hη ht))).smul
          (show 0 < 4/a^2 by positivity)
      have hd := (damp_growth e ht hc' hr').add (growth (dfund e c ht hr' hb).neg le_rfl)
      refine ⟨_, ?_, hh.add hd⟩
      have hx := price_bound ht hτ hr' hr.2.le hη ha
        (hA.trans (e.lapse_mono hb.le hr'.le hr.1))
      unfold Exterior.U at hx ⊢
      linarith only [hx]
  have hz : fund e t c b b = 0 := by simp [fund]
  have hw : damp e t c b = 0 := max_eq_right (raw_nonpos e hb hc)
  unfold T at hh
  rw [hw,hz] at hh
  unfold alpha
  linarith only [hh,show 0 ≤ damp e t c (101/100) from le_max_right _ _]

open Support

theorem low_d (e : Exterior) {ρ : ℝ} (hρ : 60 ≤ ρ) :
    e.low (101/100) ≤ 2 + 3*excessPos e ρ := by
  have hd : (1:ℝ) < 101/100 := by norm_num
  have hw : e.Z (101/100) ∈ Icc 0 (e.Z (101/100)) := ⟨e.Z_nonneg _,le_rfl⟩
  let x := e.L (101/100) (e.Z (101/100))
  have hx : 0 < x := e.L_pos hd.le hw.1
  have hx' : x ≤ 3 := (e.L_bounds hd.le hw).2.trans (by norm_num)
  have hc := e.c_mem hd.le hw
  have hk : MonotoneOn (K lStar) (Icc (0:ℝ) (1/4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun _ h => (hasDerivAt_K lStar_mem h).continuousAt.continuousWithinAt
    · exact fun _ h => (hasDerivAt_K lStar_mem (interior_subset h)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hasDerivAt_K lStar_mem (interior_subset hu)).deriv]
      linarith only [(kappa_bounds lStar_mem (interior_subset hu)).1]
  have h₀ : log x - log 2 ≤ excessPos e ρ := by
    apply le_trans _ (show excess e ρ ≤ excessPos e ρ from le_max_left _ _)
    have h := e.endpoint_score lStar_mem hρ
    unfold Exterior.score at h
    unfold x excess slack alpha
    linarith only [h,hk hc (right_mem_Icc.mpr (by norm_num)) hc.2,
      div_pos e.temperature.1 (mul_pos (by norm_num : (0:ℝ) < 2) (e.A_pos hd.le))]
  have h := log_le_sub_one_of_pos (show 0 < 2/x by positivity)
  rw [log_div (by norm_num) hx.ne'] at h
  have hg : 1-excessPos e ρ ≤ 2/x := by linarith
  rw [le_div_iff₀ hx] at hg
  refine le_trans (e.low_le_maxLoad hd) (show x ≤ _ from ?_)
  linarith only [hg, mul_le_mul_of_nonneg_right hx'
    (show 0 ≤ excessPos e ρ from le_max_right _ _)]

def fee (a : ℝ) := (4*π + 4*(4*π+7))/a

theorem fee_pos (ha : 0 < a) : 0 < fee a := by unfold fee; positivity

theorem pow_six (hb : 1 ≤ b) (hb' : b ≤ 2) : b^6 ≤ 1 + 63*(b-1) := by
  have h (n : ℕ) : b^(n+1) ≤ b^n + 2^n*(b-1) := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hb) hb' n) (sub_nonneg.mpr hb)]
  have hh := And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (And.intro (h 3) (And.intro (h 4) (h 5)))))
  norm_num at hh
  linarith only [hh]

theorem budget (ht : 0 < t) (ht' : t ≤ 1) (hτ : e.τ = 4*π*t)
    (ha : 0 < a) (hb : 1 < b) (hb' : b ≤ 101/100) (hb'' : b ≤ 1+t)
    (hA : a ≤ e.A b) (hc : b^6 ≤ c) (hη : 0 < η) {ρ : ℝ} (hρ : 60 ≤ ρ) :
    fund e t c b (101/100) ≤ 4/a^2 *
      (price η * (alpha e - e.A b) + η * (fee a + 3*excessPos e ρ/t)) := by
  have hb₀ : 0 ≤ b-1 := sub_nonneg.mpr hb.le
  have hb₁ : b-1 ≤ t := by linarith
  have hf : e.allowance b / e.A b ≤ t * fee a := by
    have hh : e.allowance b ≤ t*(4*π + 4*(4*π+7)) := by
      unfold Exterior.allowance
      rw [hτ]
      have h := mul_le_mul (show 4*(b-1) ≤ 4*t by linarith)
        (show 4*π*t + 7*(b-1) ≤ 4*π+7 by nlinarith [pi_pos])
        (by positivity) (by positivity)
      linarith only [h]
    unfold fee
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hh (ha.trans_le hA).le).trans
      (div_le_div_of_nonneg_left (by positivity) ha hA)
  refine (fund_budget ht hτ ha hb hb' hA hc hη).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  have hg : e.low (101/100)-e.low b ≤ t*fee a + 3*excessPos e ρ := by
    linarith only [e.low_lower hb, low_d e hρ, hf]
  exact (mul_le_mul_of_nonneg_left hg (div_pos hη ht).le).trans (by
    field_simp; exact le_rfl)

end HawkingRadiation.Density
