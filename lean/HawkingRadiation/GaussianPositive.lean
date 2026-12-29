import HawkingRadiation.GaussianDifferences

/-! Positivity of an inverse Laplace transform without a representation theorem.
Finite differences test the density against powers of a nonnegative function
with a strict maximum at a prescribed point. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

/-- Alternating derivatives of all orders, on the positive half-line. -/
def CompletelyMonotone (f : ℝ → ℝ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, (∀ x > 0, D 0 x = f x) ∧
    ∀ n x, 0 < x → 0 ≤ D n x ∧ HasDerivAt (D n) (-D (n+1) x) x

lemma CompletelyMonotone.nonneg {f : ℝ → ℝ} (h : CompletelyMonotone f)
    {x : ℝ} (hx : 0 < x) : 0 ≤ f x := by
  obtain ⟨D,h₀,hd⟩ := h
  rw [← h₀ x hx]
  exact (hd 0 x hx).1

lemma CompletelyMonotone.difference {f : ℝ → ℝ} (h : CompletelyMonotone f)
    {d : ℝ} (hd : 0 < d) : CompletelyMonotone (fun x => f x-f (d+x)) := by
  obtain ⟨D,h₀,hD⟩ := h
  refine ⟨fun n x => D n x-D n (d+x), fun x hx => congrArg₂ (· - ·) (h₀ x hx) (h₀ _ (add_pos hd hx)), ?_⟩
  intro n x hx
  have hm : AntitoneOn (D n) (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun y hy => (hD n y hy).2.continuousAt.continuousWithinAt)
      (f' := fun y => -D (n+1) y) ?_ ?_
    · exact fun y hy => (hD n y (interior_subset hy)).2.hasDerivWithinAt
    · exact fun y hy => neg_nonpos.mpr (hD (n+1) y (interior_subset hy)).1
  refine ⟨sub_nonneg.mpr (hm hx (add_pos hd hx) (by linarith)), ?_⟩
  refine ((hD n x hx).2.sub ((hD n _ (add_pos hd hx)).2.comp_const_add d x)).congr_deriv ?_
  ring

lemma CompletelyMonotone.toDifference {f : ℝ → ℝ} (h : CompletelyMonotone f) :
    DifferencePositive f := by
  intro x d hx hd n i
  induction n generalizing f with
  | zero => exact h.nonneg (grid_pos hx hd i)
  | succ n ih =>
    rw [← diff_step]
    simp_rw [grid_next]
    exact ih (h.difference hd)

def laplace (F : ℝ → ℝ) (x : ℝ) := ∫ u in Ioi 0, exp (-x*u)*F u

private def tilted (F : ℝ → ℝ) (d : ℝ) (n : ℕ) (u : ℝ) :=
  (1-exp (-d*u))^n*F u

private lemma differences {F : ℝ → ℝ}
    (hi : ∀ x > 0, IntegrableOn (fun u => exp (-x*u)*F u) (Ioi 0))
    (h : DifferencePositive (laplace F)) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∀ x > 0, IntegrableOn (fun u => exp (-x*u)*tilted F d n u) (Ioi 0)) ∧
    ∀ x > 0, positiveDiff (fun i => laplace (tilted F d n) (grid x d i)) := by
  induction n with
  | zero =>
    rw [show tilted F d 0 = F by ext; simp [tilted]]
    exact ⟨hi,fun x hx => h x d hx hd⟩
  | succ n ih =>
    have he (x u : ℝ) : exp (-x*u)*tilted F d (n+1) u =
        exp (-x*u)*tilted F d n u-exp (-(d+x)*u)*tilted F d n u := by
      rw [show -(d+x)*u = -d*u+(-x*u) by ring, exp_add]
      unfold tilted
      rw [pow_succ]
      ring
    constructor
    · intro x hx
      simp_rw [he]
      exact (ih.1 x hx).sub (ih.1 _ (add_pos hd hx))
    · intro x hx m i
      have hstep (j : ℕ) : laplace (tilted F d (n+1)) (grid x d j) =
          laplace (tilted F d n) (grid x d j) - laplace (tilted F d n) (grid x d (j+1)) := by
        unfold laplace
        simp_rw [he]
        rw [grid_next,integral_sub (ih.1 _ (grid_pos hx hd _))
          (ih.1 _ (add_pos hd (grid_pos hx hd _)))]
      simp_rw [hstep]
      rw [diff_step]
      exact ih.2 x hx _ _

private def bump (d u : ℝ) := exp (-d*u)*(1-exp (-d*u))

private lemma bump_integral {F : ℝ → ℝ}
    (hi : ∀ x > 0, IntegrableOn (fun u => exp (-x*u)*F u) (Ioi 0))
    (h : DifferencePositive (laplace F)) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IntegrableOn (fun u => bump d u^n*(exp (-1*u)*F u)) (Ioi 0) ∧
    0 ≤ ∫ u in Ioi 0, bump d u^n*(exp (-1*u)*F u) := by
  have he (u : ℝ) : bump d u^n*(exp (-1*u)*F u) =
      exp (-(n*d+1)*u)*tilted F d n u := by
    unfold bump tilted
    rw [show -(n*d+1)*u = n*(-d*u) + (-1*u) by ring, exp_add,exp_nat_mul,mul_pow]
    ring
  simp_rw [he]
  have hx : 0 < (n:ℝ)*d+1 := by positivity
  refine ⟨(differences hi h hd n).1 _ hx, ?_⟩
  simpa only [diff,grid,Nat.cast_zero,zero_mul,add_zero,laplace] using
    (differences hi h hd n).2 _ hx 0 0

private lemma bump_separates {G : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hc : ContinuousAt G a) (hn : G a < 0) :
    ∃ d q p : ℝ, 0 < d ∧ 0 < q ∧ q < p ∧ p < bump d a ∧
      ∀ u, q < bump d u → G u < 0 := by
  let d := log 2 / a
  have hd : 0 < d := div_pos (log_pos (by norm_num)) ha
  have he : -log (1/2)/d = a := by
    rw [one_div,log_inv,neg_neg]
    unfold d
    field_simp [show 0 < log 2 from log_pos (by norm_num)]
  let Y (x : ℝ) := -log x/d
  have hy : ContinuousAt Y (1/2) :=
    (continuousAt_log (by norm_num)).neg.div_const _
  have ht : ContinuousAt (G ∘ Y) (1/2) :=
    ContinuousAt.comp (show ContinuousAt G (Y (1/2)) by unfold Y; rw [he]; exact hc) hy
  have hg : (G ∘ Y) (1/2) < 0 := by rw [Function.comp_apply, show Y (1/2) = a from he]; exact hn
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp (ht.eventually_lt continuousAt_const hg)
  let r := min ε (1/4:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/4 := min_le_right _ _
  have hb : bump d a = 1/4 := by
    unfold bump d
    rw [neg_mul,div_mul_cancel₀ _ ha.ne',exp_neg,exp_log (by norm_num)]
    norm_num
  refine ⟨d,1/4-r^2,1/4-r^2/2,hd,by nlinarith,by nlinarith,by nlinarith,?_⟩
  intro u hu
  have ht' : dist (exp (-d*u)) (1/2) < ε := by
    refine lt_of_lt_of_le ?_ (min_le_left _ _ : r ≤ ε)
    rw [Real.dist_eq]
    unfold bump at hu
    exact (sq_lt_sq.mp (by nlinarith : (exp (-d*u) - 1/2)^2 < r^2)).trans_eq (abs_of_pos hr)
  have hh := hδ ht'
  change G (-log (exp (-d*u))/d) < 0 at hh
  rwa [log_exp,neg_mul,neg_neg,mul_div_cancel_left₀ _ hd.ne'] at hh

/-- A continuous density whose Laplace transform has nonnegative alternating differences is
nonnegative, provided its exponentially weighted integrals converge absolutely. -/
theorem inverse_laplace_nonneg {F : ℝ → ℝ}
    (hi : ∀ x > 0, IntegrableOn (fun u => exp (-x*u)*F u) (Ioi 0))
    (h : DifferencePositive (laplace F)) {a : ℝ} (ha : 0 < a)
    (hc : ContinuousAt F a) : 0 ≤ F a := by
  by_contra! hn
  let G (u : ℝ) := exp (-1*u)*F u
  have hG : IntegrableOn G (Ioi 0) := hi 1 zero_lt_one
  have hGc : ContinuousAt G a := (show ContinuousAt (fun u : ℝ => exp (-1*u)) a by
    fun_prop).mul hc
  have hGn : G a < 0 := mul_neg_of_pos_of_neg (exp_pos _) hn
  obtain ⟨d,q,p,hd,hq,hqp,hp,hs⟩ := bump_separates ha hGc hGn
  let S := {u | p < bump d u}
  have hw : Continuous (bump d) := by unfold bump; fun_prop
  have hm : MeasurableSet S := (isOpen_lt continuous_const hw).measurableSet
  let H := S.indicator (fun u => |G u|)
  have hh : IntegrableOn H (Ioi 0) := hG.abs.indicator hm
  have hn' : 0 < ∫ u in Ioi 0, H u := by
    have hh' : 0 ≤ᵐ[volume.restrict (Ioi 0)] H :=
      .of_forall fun x => Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
    rw [setIntegral_pos_iff_support_of_nonneg_ae hh' hh]
    apply volume.measure_pos_of_mem_nhds (x := a)
    filter_upwards [Ioi_mem_nhds ha, continuousAt_const.eventually_lt hw.continuousAt hp,
      hGc.eventually_lt continuousAt_const hGn] with x hx h1 h2
    refine ⟨?_,hx⟩
    rw [Function.mem_support,show H x = |G x| from Set.indicator_of_mem (show x ∈ S from h1) _]
    exact (abs_pos.mpr h2.ne).ne'
  have hpos := hq.trans hqp
  have hbound (n : ℕ) :
      (∫ u in Ioi 0, H u) ≤ (q/p)^n * ∫ u in Ioi 0, |G u| := by
    obtain ⟨hwint,hwn⟩ := bump_integral hi h hd n
    have he (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) :
        bump d u^n*G u + p^n*H u ≤ q^n*|G u| := by
      have hw₀ : 0 ≤ bump d u := mul_nonneg (exp_pos _).le
        (sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hd.le) (le_of_lt hu))))
      by_cases hx : u ∈ S
      · have hb : p < bump d u := hx
        have hn'' := hs u (hqp.trans hb)
        rw [show H u = |G u| from Set.indicator_of_mem hx _, abs_of_neg hn'']
        have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hb.le n)
          (neg_nonneg.mpr hn''.le)
        have hge := mul_nonneg (pow_nonneg hq.le n) (neg_nonneg.mpr hn''.le)
        linarith only [hle,hge]
      · rw [show H u = 0 from Set.indicator_of_notMem hx _, mul_zero,add_zero]
        by_cases hy : q < bump d u
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hw₀ n) (hs u hy).le)
            (by positivity)
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg hw₀ n)).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw₀ (le_of_not_gt hy) n)
              (abs_nonneg _))
    have hj := setIntegral_mono_on (hwint.add (hh.const_mul (p^n)))
      (hG.abs.const_mul (q^n)) measurableSet_Ioi he
    erw [integral_add hwint (hh.const_mul (p^n)),integral_const_mul,integral_const_mul] at hj
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hpos n)]
    linarith only [hj,hwn]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq.le hpos.le)
    ((div_lt_one hpos).mpr hqp)).mul_const (∫ u in Ioi 0, |G u|)
  rw [zero_mul] at ht
  exact hn'.not_ge (ge_of_tendsto ht (.of_forall hbound))

end HawkingRadiation.Uniform
