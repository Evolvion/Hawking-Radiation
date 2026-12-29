import HawkingRadiation.DensityBudget

/-! # Transporting the radial estimate through the change of coordinates -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

def jac (r : ℝ → ℝ) (s : ℝ) := if s ≤ 1 then 1 else 1/(r s)^2
def speed (e : Exterior) (t : ℝ) (r : ℝ → ℝ) (s : ℝ) :=
  jac r s * e.Dcore (r s) / (t*e.A (r s))

/-- The two coordinate equations on either side of the change at one.
Only continuity is imposed at the switch and at the initial point. -/
structure Core (e : Exterior) (t u : ℝ) (r : ℝ → ℝ) : Prop where
  scale : e.τ = 4*π*t
  start : u ∈ Ioc 0 1
  top : r u = 101/100
  region : ∀ s ≥ u, r s ∈ Ioc 1 (101/100)
  cont : ContinuousOn r (Ici u)
  ode : ∀ s > u, s ≠ 1 → HasDerivAt r (-speed e t r s) s

/-- The identities peculiar to the constant-lapse RN core. -/
structure Charged (e : Exterior) : Prop where
  lapse : ∀ w ∈ Ioc (1:ℝ) (101/100), e.A w = alpha e
  charge : ∀ w ∈ Ioc (1:ℝ) (101/100), e.Jcore w = L e w

variable {e f : Exterior} {t u v s b c m M γ δ : ℝ} {r R : ℝ → ℝ}

theorem Core.pos (h : Core e t u r) : 0 < t :=
  pos_of_mul_pos_right (h.scale ▸ e.temperature.1 : 0 < 4*π*t) (by positivity)

theorem Core.jac_bounds (h : Core e t u r) (hs : u ≤ s) :
    Density.jac r s ∈ Icc (1/2) 1 := by
  obtain ⟨hl,hu⟩ := h.region s hs
  unfold Density.jac
  split
  · norm_num
  have hp : 0 < r s := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem Core.speed_eq (h : Core e t u r) (hs : u ≤ s) :
    Density.speed e t r s = t * Throat.W (y e (r s)) * jac r s / e.A (r s) := by
  have ht := h.pos
  have hr := (h.region s hs).1
  have ha := e.A_pos hr.le
  rw [Density.speed,D_eq hr h.scale]
  field_simp

theorem Core.cy (h : Core e t u r) : ContinuousOn (fun s => y e (r s)) (Ici u) :=
  fun s hs => ((dy (h.region s hs).1 h.scale).continuousAt.comp_continuousWithinAt (h.cont s hs))

theorem Core.dy (h : Core e t u r) (hs : u < s) (hs' : s ≠ 1) :
    HasDerivAt (fun z => y e (r z)) (jac r s * (e.Jcore (r s) / L e (r s))) s := by
  have ht := h.pos
  have hr := (h.region s hs.le).1
  have ha := e.A_pos hr.le
  have hD := D_pos e hr
  have hl := L_pos e hr
  apply ((Density.dy hr h.scale).comp s (h.ode s hs hs')).congr_deriv
  unfold Density.speed
  field_simp

theorem Core.cfund (h : Core e t u r) (c : ℝ) (hb : 1 < b) :
    ContinuousOn (fun s => fund e t c b (r s)) (Ici u) :=
  fun s hs => ((dfund e c h.pos (h.region s hs).1 hb).continuousAt.comp_continuousWithinAt
    (h.cont s hs))

theorem Core.dfund (h : Core e t u r) (c : ℝ) (hb : 1 < b) (hs : u < s) (hs' : s ≠ 1) :
    HasDerivAt (fun z => fund e t c b (r z))
      (-(jac r s * L e (r s) * damp e t c (r s) / (2*t))) s := by
  have ht := h.pos
  have hr := (h.region s hs.le).1
  have ha := e.A_pos hr.le
  have hD := D_pos e hr
  apply ((Density.dfund e c h.pos hr hb).comp s (h.ode s hs hs')).congr_deriv
  unfold rate Density.speed
  field_simp

theorem anti {F : ℝ → ℝ} {a z : ℝ} (haz : a ≤ z)
    (h : ContinuousOn F (Icc a z))
    (hd : ∀ x ∈ Ioo a z, x ≠ 1 → ∃ d, HasDerivAt F d x ∧ d ≤ 0) : F z ≤ F a := by
  have hh {l r : ℝ} (hl : a ≤ l) (hr : r ≤ z) (hlr : l ≤ r) (hs : r ≤ 1 ∨ 1 ≤ l) :
      F r ≤ F l := by
    have hg (x : ℝ) (hx : x ∈ interior (Icc l r)) : ∃ d, HasDerivAt F d x ∧ d ≤ 0 := by
      rw [interior_Icc] at hx
      exact hd x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩ (by rcases hs with ht|ht <;>
        linarith [hx.1,hx.2])
    have hm : AntitoneOn F (Icc l r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc l r) (h.mono (Icc_subset_Icc hl hr))
      · exact fun x hx => (hg x hx).choose_spec.1.differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨d,hder,hneg⟩ := hg x hx
        exact hder.deriv.symm ▸ hneg
    exact hm (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr
  rcases le_total z 1 with hz|hz
  · exact hh le_rfl le_rfl haz (.inl hz)
  rcases le_total 1 a with ha|ha
  · exact hh le_rfl le_rfl haz (.inr ha)
  exact (hh ha le_rfl hz (.inr le_rfl)).trans (hh le_rfl hz ha (.inl le_rfl))

theorem Core.anti (h : Core e t u r) : AntitoneOn r (Ici u) := by
  intro x hx z _ hxz
  apply Density.anti hxz (h.cont.mono (fun _ hw => le_trans hx hw.1))
  intro k hk hk'
  have hu := lt_of_le_of_lt (show u ≤ x from hx) hk.1
  have hp := (h.region k hu.le).1
  have ha := e.A_pos hp.le
  have hd := D_pos e hp
  have hj : 0 < jac r k := lt_of_lt_of_le (by norm_num) (h.jac_bounds hu.le).1
  have ht := h.pos
  exact ⟨_,h.ode k hu hk',neg_nonpos.mpr (by unfold Density.speed; positivity)⟩

theorem Core.y_upper (h : Core e t u r) (hM : 2 ≤ M) (h₀ : y e (101/100) ≤ M*u)
    (hs : u ≤ s) : y e (r s) ≤ M*s := by
  have hh : y e (r s) - M*s ≤ y e (r u) - M*u := by
    apply Density.anti (F := fun x => y e (r x) - M*x) hs
      ((h.cy.sub (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self)
    intro x hx hx'
    have hw := h.region x hx.1.le
    have hu : r x ^ 6 ≤ 2 :=
      (pow_le_pow_left₀ (zero_lt_one.trans hw.1).le hw.2 6).trans (by norm_num)
    have hL := L_pos e hw.1
    have hj : e.Jcore (r x) / L e (r x) ≤ M := by
      rw [div_le_iff₀ hL]
      exact (J_upper e hw.1).trans (mul_le_mul_of_nonneg_right (hu.trans hM) hL.le)
    have hz := h.jac_bounds hx.1.le
    refine ⟨_, (h.dy hx.1 hx').fun_sub ((hasDerivAt_id' x).const_mul M), sub_nonpos.mpr ?_⟩
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left hj (by linarith [hz.1])).trans
      (mul_le_of_le_one_left (by linarith) hz.2)
  rw [h.top] at hh
  linarith

theorem Core.y_lower (h : Core f t v R) (hf : Charged f) (hm : m ≤ 1/2)
    (h₀ : m*v ≤ y f (101/100)) (hs : v ≤ s) : m*s ≤ y f (R s) := by
  have hh : m*s - y f (R s) ≤ m*v - y f (R v) := by
    apply Density.anti (F := fun x => m*x - y f (R x)) hs
      (((continuousOn_const.mul continuousOn_id).sub h.cy).mono Icc_subset_Ici_self)
    intro x hx hx'
    have hw := h.region x hx.1.le
    have hL := L_pos f hw.1
    refine ⟨_, ((hasDerivAt_id' x).const_mul m).fun_sub (h.dy hx.1 hx'), sub_nonpos.mpr ?_⟩
    rw [hf.charge _ hw,div_self hL.ne',mul_one,mul_one]
    exact hm.trans (h.jac_bounds hx.1.le).1
  rw [h.top] at hh
  linarith

private theorem ratio (ht : 0 < t) (hτ : e.τ = 4*π*t) {x z : ℝ} (hx : 1 < x)
    (hy : y e x ≤ z) (c : ℝ) :
    e.Jcore x / L e x ≤ c + √z * L e x * damp e t c x / 2 := by
  have hL := L_pos e hx
  have hd := D_pos e hx
  have hr := root_pos e ht hx
  have hz := (y_pos e hx).trans_le hy
  have hz' : 1 ≤ √z * root e t x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,root_sq e ht hx,sq_sqrt hz.le,← mul_div_assoc,one_le_div ht]
    exact (yL_lower hx hτ).trans (mul_le_mul_of_nonneg_right hy hL.le)
  have hw : 0 ≤ damp e t c x := le_max_right _ _
  rcases le_total (e.Jcore x) (c*L e x) with hj|hj
  · exact ((div_le_iff₀ hL).mpr hj).trans (le_add_of_nonneg_right (by positivity))
  have hs : 0 ≤ (e.Jcore x - c*L e x)/e.Dcore x := div_nonneg (sub_nonneg.mpr hj) hd.le
  have hi : e.Jcore x / L e x ≤ c + L e x * ((e.Jcore x - c*L e x)/e.Dcore x) / 2 := by
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hj)
      (show 0 ≤ L e x ^ 2 - 2*e.Dcore x by linarith [L_sq e hx, sq_nonneg e.τ])]
  apply hi.trans
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [mul_comm (√z),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sqrt_nonneg z))
  unfold raw
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hs hz'

private def extend (f : Exterior) (v : ℝ) (R : ℝ → ℝ) (s : ℝ) :=
  if s ≤ v then y f (101/100) + (s-v) else y f (R s)

private theorem extend_eq (h : Core f t v R) (hs : v ≤ s) :
    extend f v R s = y f (R s) := by
  unfold extend
  split
  · have hh : s = v := by linarith
    simp [hh,h.top]
  · rfl

private theorem extend_early (h : Core f t v R) (hf : Charged f) (hs : s ≤ 1) :
    extend f v R s = y f (101/100) + (s-v) := by
  rcases le_total s v with hx|hx
  · exact ite_eq_left hx
  rw [extend_eq h hx]
  have hg (x : ℝ) (hw : x ∈ Ioo v s) :
      HasDerivAt (fun z => y f (R z)-z) 0 x := by
    have hh := h.region x hw.1.le
    apply ((h.dy hw.1 (hw.2.trans_le hs).ne).fun_sub (hasDerivAt_id' x)).congr_deriv
    rw [hf.charge _ hh,div_self (L_pos f hh.1).ne',jac,ite_eq_left (hw.2.le.trans hs)]
    norm_num
  have hc : ContinuousOn (fun z => y f (R z)-z) (Icc v s) :=
    (h.cy.sub continuousOn_id).mono Icc_subset_Ici_self
  have h₁ := anti hx hc (fun x hw _ => ⟨_,hg x hw,le_rfl⟩)
  have h₂ := anti hx hc.neg (fun x hw _ => ⟨_,(hg x hw).neg,by norm_num⟩)
  simp only [Pi.neg_apply,h.top] at h₁ h₂
  linarith

private theorem extend_cont (h : Core f t v R) (hf : Charged f) :
    Continuous (extend f v R) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_or_ge s 1 with hs|hs
  · have hc : ContinuousAt (fun z => y f (101/100) + (z-v)) s := by fun_prop
    exact hc.congr (by filter_upwards [Iio_mem_nhds hs] with z hz
                       exact (extend_early h hf (le_of_lt hz)).symm)
  rcases lt_or_eq_of_le (h.start.2.trans hs) with hw|hw
  · exact (h.cy.continuousAt (Ici_mem_nhds hw)).congr (by
      filter_upwards [Ici_mem_nhds hw] with z hz
      exact (extend_eq h hz).symm)
  subst s
  apply continuousAt_iff_continuous_left_right.mpr
  constructor
  · have hc : ContinuousAt (fun z => y f (101/100) + (z-v)) v := by fun_prop
    exact hc.continuousWithinAt.congr (fun z hz => extend_early h hf
      (le_trans hz h.start.2)) (extend_early h hf h.start.2)
  · exact (h.cy v self_mem_Ici).congr (fun _ hx => extend_eq h hx) (extend_eq h le_rfl)

private theorem extend_deriv (h : Core f t v R) (hf : Charged f) (hs : s ≠ 1) :
    HasDerivAt (extend f v R) (jac R s) s := by
  rcases lt_or_gt_of_ne hs with hs|hs
  · rw [jac,ite_eq_left hs.le]
    apply (((hasDerivAt_id' s).sub_const v).const_add (y f (101/100))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with z hz
    exact extend_early h hf (le_of_lt hz)
  have hx := h.start.2.trans_lt hs
  have hw := h.region s hx.le
  have hd := h.dy hx hs.ne'
  rw [hf.charge _ hw,div_self (L_pos f hw.1).ne',mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with z hz
  exact extend_eq h hz

/-- Starting the two profiles at their own optical times is essential
to retain the cancellation of the initial shifts. -/
theorem shift (h : Core e t u r) (g : Core f t v R) (hf : Charged f)
    (hM : 2 ≤ M) (h₀ : y e (101/100) ≤ M*u) (hb : 1 < b) (hc : b^6 ≤ c)
    (hg : 0 ≤ γ) (hj : ∀ x ≥ 1, jac r x - jac R x ≤ γ*t)
    (hd : y e (101/100)-u - (y f (101/100)-v) ≤ δ*t)
    (hs : u ≤ s) (hs' : v ≤ s) :
    y e (r s) - y f (R s) ≤ δ*t + (c-1 + γ*t)*s +
      t*√(M*s)*fund e t c b (101/100) := by
  have ht := h.pos
  have hc' : 1 ≤ c := (one_le_pow₀ hb.le).trans hc
  have hm : 0 < M := by linarith
  let T (x : ℝ) := y e (r x) - extend f v R x - (c-1+γ*t)*x +
    t*√(M*s)*fund e t c b (r x)
  have hh : T s ≤ T u := by
    apply anti hs
    · exact (((h.cy.sub (extend_cont g hf).continuousOn).sub
        (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (h.cfund c hb))).mono Icc_subset_Ici_self
    intro x hx hx'
    have hw := h.region x hx.1.le
    have hz := ratio ht h.scale hw.1
      ((h.y_upper hM h₀ hx.1.le).trans (mul_le_mul_of_nonneg_left hx.2.le hm.le)) c
    have hdiff : jac r x - jac R x ≤ γ*t := by
      rcases le_total x 1 with hx|hx
      · simp only [jac,ite_eq_left hx,sub_self]; positivity
      exact hj x hx
    refine ⟨_, (((h.dy hx.1 hx').fun_sub (extend_deriv g hf hx')).fun_sub
      ((hasDerivAt_id' x).const_mul (c-1+γ*t))).fun_add
      ((h.dfund c hb hx.1 hx').const_mul (t*√(M*s))), ?_⟩
    have hq := h.jac_bounds hx.1.le
    have hw' := mul_le_mul_of_nonneg_left hz (show 0 ≤ jac r x by linarith [hq.1])
    have he := mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr hc')
    rw [mul_neg,← mul_div_assoc (t*√(M*s)),show t*√(M*s)*(jac r x*L e (r x)*damp e t c (r x))/(2*t) =
      √(M*s)*(jac r x*L e (r x)*damp e t c (r x))/2 by field_simp]
    linarith only [hw',he,hdiff]
  unfold T at hh
  rw [h.top,extend_eq g hs',extend_early g hf h.start.2] at hh
  have hz := fund_nonneg e t hb hc (h.region s hs).1
  linarith only [hh,hd,mul_nonneg (show 0 ≤ t*√(M*s) by positivity) hz,
    mul_nonneg (add_nonneg (sub_nonneg.mpr hc') (mul_nonneg hg ht.le)) h.start.1.le]

end HawkingRadiation.Density
