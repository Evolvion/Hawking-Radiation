import HawkingRadiation.Geometry

/-! # The throat barrier

The quantity j may change sign any number of times. We use the last
zero before the point being tested, not a global sign hypothesis.
The final estimate holds up to the horizon.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

/-- Last-contact comparison on the part of an interval where the
differential inequality is known. -/
theorem last_contact {a b k : ℝ} {j F : ℝ → ℝ} (hab : a ≤ b)
    (hj : ContinuousOn j (Icc a b)) (hf : ContinuousOn F (Icc a b))
    (ha : F a ≤ k) (hb : 0 < j b)
    (hzero : ∀ x ∈ Icc a b, j x = 0 → F x ≤ k)
    (hd : ∀ x ∈ Ioo a b, 0 < j x → ∃ d, HasDerivAt F d x ∧ d ≤ 0) : F b ≤ k := by
  let S := {x | x ∈ Icc a b ∧ j x = 0}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hj continuousOn_const) (fun _ hx => hx.1)
  have ex : ∃ c ∈ Icc a b, F c ≤ k ∧ ∀ x ∈ Ioo c b, 0 < j x := by
    have restart : ∀ x ∈ Icc a b, j x ≤ 0 → ∃ y ∈ S, x ≤ y := by
      intro x hx hx'
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc hx.2
        (hj.mono (Icc_subset_Icc_left hx.1)) (show (0:ℝ) ∈ Icc (j x) (j b) from ⟨hx',hb.le⟩)
      exact ⟨y, ⟨⟨hx.1.trans hy.1,hy.2⟩,he⟩,hy.1⟩
    by_cases h : S.Nonempty
    · obtain ⟨c, hc, hmax⟩ := hS.exists_isGreatest h
      refine ⟨c, hc.1, hzero _ hc.1 hc.2, ?_⟩
      intro x hx
      by_contra! hle
      obtain ⟨_,hy,hy'⟩ := restart x ⟨hc.1.1.trans hx.1.le, hx.2.le⟩ hle
      exact hx.1.not_ge (hy'.trans (hmax hy))
    · refine ⟨a, ⟨le_rfl,hab⟩, ha, ?_⟩
      intro x hx
      by_contra! hle
      obtain ⟨y,hy,_⟩ := restart x ⟨hx.1.le,hx.2.le⟩ hle
      exact h ⟨y,hy⟩
  obtain ⟨c, hc, hc', hp⟩ := ex
  have hm : AntitoneOn F (Icc c b) := by
    have he (x : ℝ) (hx : x ∈ interior (Icc c b)) := by
      rw [interior_Icc] at hx
      exact hd x ⟨hc.1.trans_lt hx.1,hx.2⟩ (hp x hx)
    apply antitoneOn_of_deriv_nonpos (convex_Icc c b) (hf.mono (Icc_subset_Icc_left hc.1))
    · exact fun x hx => (he x hx).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,hder,hneg⟩ := he x hx
      exact hder.deriv.symm ▸ hneg
  exact (hm ⟨le_rfl,hc.2⟩ ⟨hc.2,le_rfl⟩ hc.2).trans hc'

namespace Exterior

variable (e : Exterior) {r : ℝ}

/-- The product A g, called U in Section V and F in Section XII. -/
def potential (r : ℝ) : ℝ := e.A r * e.g r
def redshift (r : ℝ) : ℝ := e.A r * (1 + 2 * e.P r)
def j (r : ℝ) : ℝ := e.redshift r + 5 * e.g r
def barrier (r : ℝ) : ℝ := e.j r ^ 2 / r ^ 6 - 4 * r ^ 6 * e.potential r

theorem g_nonneg (hr : 1 ≤ r) : 0 ≤ e.g r :=
  mul_nonneg (e.A_pos hr).le (e.f_nonneg hr)

theorem potential_nonneg (hr : 1 ≤ r) : 0 ≤ e.potential r :=
  mul_nonneg (e.A_pos hr).le (e.g_nonneg hr)

theorem dpotential (hr : 1 < r) :
    HasDerivAt e.potential (e.A r * (e.j r - 6 * e.g r) / r) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  apply ((e.dA hr).fun_mul (e.dg hr)).congr_deriv
  unfold j redshift g
  field_simp
  ring

theorem dredshift (hr : 1 < r) :
    HasDerivAt e.redshift ((2 * e.A r - 2 * e.redshift r + 5 * e.g r * e.U r -
      2 * e.A r * e.V r) / r) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  apply ((e.dA hr).fun_mul (((e.dP hr).const_mul 2).const_add 1)).congr_deriv
  unfold redshift g U V
  field_simp
  ring

theorem dj (hr : 1 < r) :
    HasDerivAt e.j ((2*e.A r + 3*e.j r - 20*e.g r - 2*e.A r*e.V r) / r) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  apply ((e.dredshift hr).fun_add ((e.dg hr).const_mul 5)).congr_deriv
  unfold j redshift g U V
  field_simp
  ring

theorem dbarrier (hr : 1 < r) : HasDerivAt e.barrier
    (2 * e.j r * (2 * (1 - r ^ 12) * e.A r - 20 * e.g r - 2 * e.A r * e.V r) / r ^ 7) r := by
  have hr0 : 0 < r := by linarith
  have hid := (hasDerivAt_id' r).fun_pow 6
  apply ((((e.dj hr).fun_pow 2).fun_div hid (pow_ne_zero _ hr0.ne')).fun_sub
    ((hid.const_mul 4).fun_mul (e.dpotential hr))).congr_deriv
  unfold potential
  field_simp
  ring

theorem j_bound (hr : 1 ≤ r) :
    e.j r ≤ r ^ 3 * √(e.τ ^ 2 + 4 * r ^ 6 * e.potential r) := by
  have hr0 : 0 < r := by linarith
  have hf := e.potential_nonneg hr
  rcases le_or_gt (e.j r) 0 with hj | hj
  · exact hj.trans (by positivity)
  have hc : ContinuousOn e.j (Icc 1 r) := by
    have h₁ := e.cf.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    have h₂ := e.cA.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    have h₃ := e.cP.mono (show Icc 1 r ⊆ Ici 1 from Icc_subset_Ici_self)
    unfold j redshift g
    fun_prop
  have hcB : ContinuousOn e.barrier (Icc 1 r) := by
    have hp : ContinuousOn e.potential (Icc 1 r) :=
      (e.cA.mul (e.cA.mul e.cf)).mono Icc_subset_Ici_self
    have hn (x : ℝ) (hx : x ∈ Icc 1 r) : x ^ 6 ≠ 0 := by
      have : 0 < x := by linarith [hx.1]
      positivity
    unfold barrier
    fun_prop (disch := exact hn _ ‹_›)
  have hb : e.barrier r ≤ e.τ ^ 2 := by
    refine last_contact hr hc hcB ?_ hj ?_ ?_
    · simp [barrier, j, redshift, g, potential, e.horizon, τ]
    · intro s hs hz
      have hp := e.potential_nonneg hs.1
      simp only [barrier, hz, zero_pow (by decide : 2 ≠ 0), zero_div]
      linarith [show 0 ≤ 4*s^6*e.potential s by positivity, sq_nonneg e.τ]
    · intro s hs hjs
      have hs0 : 0 < s := by linarith [hs.1]
      have h₁ := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 2 by norm_num)
          (sub_nonpos.mpr (one_le_pow₀ hs.1.le (n := 12)))) (e.A_pos hs.1.le).le
      have h₂ : 0 ≤ 20 * e.g s := mul_nonneg (by norm_num) (e.g_nonneg hs.1.le)
      have h₃ := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
        (e.A_pos hs.1.le).le) (e.V_nonneg hs.1.le)
      exact ⟨_, e.dbarrier hs.1, div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h₁,h₂,h₃]))
        (by positivity)⟩
  rw [barrier, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < r^6)] at hb
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

/-- The noncharge part of the shifted comparison used in Section X. -/
def Dcore (r : ℝ) := r ^ 2 * e.potential r
def Jcore (r : ℝ) := r * (e.j r - 4 * e.g r)

theorem dDcore (hr : 1 < r) : HasDerivAt e.Dcore (e.A r * e.Jcore r) r := by
  have hr0 : 0 < r := by linarith
  apply (((hasDerivAt_id' r).fun_pow 2).fun_mul (e.dpotential hr)).congr_deriv
  unfold Jcore potential
  field_simp
  ring

theorem dJcore (hr : 1 < r) : HasDerivAt e.Jcore
    (2*e.A r + 4*e.g r*e.U r - 2*e.A r*e.V r) r := by
  have hr0 : 0 < r := by linarith
  have hf := e.f_pos hr
  apply ((hasDerivAt_id' r).fun_mul ((e.dj hr).fun_sub ((e.dg hr).const_mul 4))).congr_deriv
  unfold j redshift g U
  field_simp
  ring

end Exterior
end HawkingRadiation
