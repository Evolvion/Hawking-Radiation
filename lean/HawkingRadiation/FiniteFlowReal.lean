import HawkingRadiation.HotPhysical

/-! Solving the spherical equation on the full open exterior. Finite
initial-value solutions with a common anchor agree on overlaps. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {g : ℝ → ℝ} {a b k t x : ℝ}

private theorem finite_real (hg : Speed g t) (ha : t < a) (hab : a ≤ b) (k u v : ℝ) :
    ∃ w : Wave g k (Ioo a b), w.u a = u ∧ w.v a = v ∧
      ContinuousOn w.u (Icc a b) ∧ ContinuousOn w.v (Icc a b) := by
  let c (r : ℝ) := k/(r^2*g r)
  let d (r : ℝ) := -(k*r^2)/g r
  have hc : ContinuousOn g (Icc a b) :=
    fun r hr => (hg.diff (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hp (r : ℝ) (hr : r ∈ Icc a b) := hg.pos (ha.trans_le hr.1)
  have hrp (r : ℝ) (hr : r ∈ Icc a b) := hg.radius_pos (ha.trans_le hr.1)
  have hc₁ : ContinuousOn c (Icc a b) :=
    continuousOn_const.div ((continuousOn_id.pow 2).mul hc)
      (fun r hr => (mul_pos (pow_pos (hrp r hr) 2) (hp r hr)).ne')
  have hc₂ : ContinuousOn d (Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).neg.div hc (fun r hr => (hp r hr).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  let L := max 1 (max C D)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let F (r : ℝ) (z : ℝ × ℝ) := (c r*z.2,d r*z.1)
  have hcf (y : ℝ → ℝ × ℝ) (h : ContinuousOn y (Icc a b)) :
      ContinuousOn (fun r => F r (y r)) (Icc a b) :=
    (hc₁.mul h.snd).prodMk (hc₂.mul h.fst)
  have hl (r : ℝ) (hr : r ∈ Icc a b) (y z : ℝ × ℝ) :
      ‖F r y-F r z‖ ≤ L*‖y-z‖ := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖c r*y.2-c r*z.2‖ ≤ _
      rw [← mul_sub,norm_mul]
      exact mul_le_mul ((hC r hr).trans ((le_max_left _ D).trans (le_max_right _ _)))
        (norm_snd_le (y-z)) (norm_nonneg _) hL.le
    · change ‖d r*y.1-d r*z.1‖ ≤ _
      rw [← mul_sub,norm_mul]
      exact mul_le_mul ((hD r hr).trans ((le_max_right C _).trans (le_max_right _ _)))
        (norm_fst_le (y-z)) (norm_nonneg _) hL.le
  obtain ⟨y,hy,cy,dy⟩ := finite_ivp hab hL (u,a^2*v) F hcf hl
  have hv (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun s => s^2*((y s).2/s^2)) (-(k*r^2*(y r).1)/g r) r := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (dy r hr)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds (hrp r (Ioo_subset_Icc_self hr))] with s hs
      exact mul_div_cancel₀ _ (pow_pos (show 0 < s from hs) 2).ne'
    · change d r*(y r).1 = _
      unfold d
      ring
  have hu (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun s => (y s).1) (k*((y r).2/r^2)/g r) r := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r (dy r hr)
    refine h.congr_deriv ?_
    change c r*(y r).2 = _
    have h₁ := hp r (Ioo_subset_Icc_self hr)
    have h₂ := hrp r (Ioo_subset_Icc_self hr)
    unfold c
    field_simp
  refine ⟨{ u := fun r => (y r).1, v := fun r => (y r).2/r^2
            du := fun {r} => hu r, dflux := fun {r} => hv r },
    by simp [hy], ?_, cy.fst, cy.snd.div (continuousOn_id.pow 2)
      (fun r hr => (pow_pos (hrp r hr) 2).ne')⟩
  simp only [hy]
  exact mul_div_cancel_left₀ _ (pow_pos (hg.radius_pos ha) 2).ne'

private theorem finite_anchored (hg : Speed g t) (ha : t < a) (hx : x ∈ Ioo a b)
    (k u v : ℝ) : ∃ w : Wave g k (Ioo a b), w.u x = u ∧ w.v x = v := by
  have hab := hx.1.trans hx.2
  obtain ⟨f,fu,fv,cfu,cfv⟩ := finite_real hg ha hab.le k 1 0
  obtain ⟨q,qu,qv,cqu,cqv⟩ := finite_real hg ha hab.le k 0 1
  have hw : f.wronskian q x = a^2 := by
    have hc : ContinuousOn (f.wronskian q) (Icc a x) :=
      ((continuousOn_id.pow 2).mul ((cfu.mul cqv).sub (cfv.mul cqu))).mono
        (Icc_subset_Icc_right hx.2.le)
    have hd (r : ℝ) (hr : r ∈ Ioo a x) := f.dwronskian q
      (show r ∈ Ioo a b from ⟨hr.1,hr.2.trans hx.2⟩) (hg.radius_pos (ha.trans hr.1))
    obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope (f.wronskian q) (fun _ => 0) hx.1 hc hd
    have he' := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hx.1).ne')
    simpa [Wave.wronskian,fu,fv,qu,qv] using he'
  have hp := hg.radius_pos ha
  unfold Wave.wronskian at hw
  refine ⟨f.combine q (x^2*(u*q.v x-v*q.u x)/a^2) (x^2*(v*f.u x-u*f.v x)/a^2),?_,?_⟩
  · simp only [Wave.combine]
    field_simp
    linear_combination u*hw
  · simp only [Wave.combine]
    field_simp
    linear_combination v*hw

private def restrictWave {s r : Set ℝ} (w : Wave g k s) (h : r ⊆ s) : Wave g k r :=
  {u := w.u, v := w.v, du := fun hr => w.du (h hr), dflux := fun hr => w.dflux (h hr)}

/-- Arbitrary real Cauchy data at any interior wall. -/
theorem real_wave (hg : Speed g t) (hx : t < x) (k u v : ℝ) :
    ∃ w : Wave g k (Ioi t), w.u x = u ∧ w.v x = v := by
  let a (r : ℝ) := (t+min x r)/2
  let b (r : ℝ) := max x r+1
  let S (r : ℝ) := Ioo (a r) (b r)
  have ha (r : ℝ) (hr : t < r) : t < a r := by
    unfold a
    linarith [lt_min hx hr]
  have hx' (r : ℝ) (hr : t < r) : x ∈ S r := by
    unfold S a b
    constructor <;> linarith [min_le_left x r,le_max_left x r]
  have hr' (r : ℝ) (hr : t < r) : r ∈ S r := by
    unfold S a b
    constructor <;> linarith [min_le_right x r,le_max_right x r]
  choose w hw using fun r hr => finite_anchored hg (ha r hr) (hx' r hr) k u v
  let U (r : ℝ) := if h : t < r then (w r h).u r else 0
  let V (r : ℝ) := if h : t < r then (w r h).v r else 0
  have he (r : ℝ) (hr : t < r) (s : ℝ) (hs : s ∈ S r) :
      U s = (w r hr).u s ∧ V s = (w r hr).v s := by
    have hs' := (ha r hr).trans hs.1
    let T := S s ∩ S r
    have hc : Convex ℝ T := (convex_Ioo _ _).inter (convex_Ioo _ _)
    have hp : T ⊆ Ioi 0 := fun _ h => hg.radius_pos ((ha r hr).trans h.2.1)
    have hh := (restrictWave (w s hs') (show T ⊆ S s from inter_subset_left)).eq_of_data
      (restrictWave (w r hr) (show T ⊆ S r from inter_subset_right)) hc hp
      (show x ∈ T from ⟨hx' s hs',hx' r hr⟩) (show s ∈ T from ⟨hr' s hs',hs⟩)
      ((hw s hs').1.trans (hw r hr).1.symm) ((hw s hs').2.trans (hw r hr).2.symm)
    simp only [U,V,dite_eq_left hs']
    exact hh
  have hu (r : ℝ) (hr : t < r) : HasDerivAt U (k*V r/g r) r := by
    rw [(he r hr r (hr' r hr)).2]
    refine ((w r hr).du (hr' r hr)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hr' r hr)] with s hs
    exact (he r hr s hs).1
  have hv (r : ℝ) (hr : t < r) :
      HasDerivAt (fun y => y^2*V y) (-(k*r^2*U r)/g r) r := by
    rw [(he r hr r (hr' r hr)).1]
    refine ((w r hr).dflux (hr' r hr)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hr' r hr)] with s hs
    rw [(he r hr s hs).2]
  refine ⟨{u := U, v := V, du := fun {r} => hu r, dflux := fun {r} => hv r},?_⟩
  simp only [U,V,dite_eq_left hx]
  exact hw x hx

end HawkingRadiation.Uniform
