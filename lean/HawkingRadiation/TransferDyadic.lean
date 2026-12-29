import HawkingRadiation.Scattering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform loss on an expanded dyadic annulus

Write [a,8a] for the expanded annulus, and [2a,4a] for its central
dyad. Averaging over the two linear radius windows leads to an explicit
constant. The loss is independent of the initial direction of the real
wave. No measurable choice of maximizing vectors is needed.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a b t x z : ℝ}

namespace Wave

variable (w : Wave g k (Ioi t))

/-- Rotate to the free frame based at a given cut. -/
def rotating (y : ℝ → ℝ) (z r : ℝ) : ℝ :=
  w.u r * sin (k * (y r - y z)) + w.v r * cos (k * (y r - y z))

theorem drotating {y : ℝ → ℝ} (z : ℝ) {r : ℝ} (hr : t < r) (hr₀ : 0 < r)
    (hy : HasDerivAt y (1 / g r) r) :
    HasDerivAt (w.rotating y z) (-2 * w.v r * cos (k * (y r - y z)) / r) r := by
  have hd := (hy.sub_const (y z)).const_mul k
  refine (((w.du hr).fun_mul hd.sin).fun_add
    ((w.dv hr hr₀).fun_mul hd.cos)).congr_deriv ?_
  ring

/-- Dual energy inequality, a pointwise substitute for Cauchy--Schwarz
on the integrated Duhamel formula. -/
theorem rotation_bound (ht : 0 ≤ t) (ha : t < a) {y : ℝ → ℝ}
    (hy : ∀ r ∈ Icc a (8 * a), HasDerivAt y (1 / g r) r)
    (hx : a ≤ x) (hxz : x ≤ z) (hz : z ≤ 8 * a) :
    (w.v z - w.rotating y z x) ^ 2 ≤ 8 * (w.energy x - w.energy z) := by
  have ha₀ := ht.trans_lt ha
  have hm (d : ℝ) : AntitoneOn
      (fun r => w.energy r + 2 * d * w.rotating y z r - d ^ 2 * r / a)
      (Icc a (8 * a)) := by
    apply anti_of_deriv (convex_Icc a (8 * a))
    intro r hr
    have hr₀ := ha₀.trans_le hr.1
    have hr' := ha.trans_le hr.1
    have hd := ((w.denergy hr' hr₀).fun_add
      ((w.drotating z hr' hr₀ (hy r hr)).const_mul (2 * d))).fun_sub
      (((hasDerivAt_id' r).const_mul (d ^ 2)).div_const a)
    refine ⟨_, hd, ?_⟩
    let c := cos (k * (y r - y z))
    have hc : c ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hi : 0 ≤ 4 * w.v r ^ 2 + 4 * d * w.v r * c + d ^ 2 := by
      nlinarith only [sq_nonneg (2 * w.v r + d * c),
        mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hc)]
    field_simp
    unfold c at hi
    nlinarith only [mul_nonneg ha₀.le hi, mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hr.1)]
  let d := (w.v z - w.rotating y z x) / 8
  have he := hm d ⟨hx, hxz.trans hz⟩ ⟨hx.trans hxz, hz⟩ hxz
  dsimp only at he
  rw [show w.rotating y z z = w.v z by simp [rotating]] at he
  have hw : d ^ 2 * z / a - d ^ 2 * x / a ≤ 8 * d ^ 2 := by
    rw [← sub_div, div_le_iff₀ ha₀]
    nlinarith only [mul_nonneg (sq_nonneg d) (show 0 ≤ 8 * a - z + x by linarith)]
  unfold d at he hw
  linarith

theorem pointwise_loss (ht : 0 ≤ t) (ha : t < a) {y : ℝ → ℝ}
    (hy : ∀ r ∈ Icc a (8 * a), HasDerivAt y (1 / g r) r)
    (hx : a ≤ x) (hxz : x ≤ z) (hz : z ≤ 8 * a) :
    w.energy a * sin (k * (y z - y x)) ^ 2 ≤
      25 * (w.energy a - w.energy (8 * a)) + 4 * w.v x ^ 2 + 3 * w.v z ^ 2 := by
  let d := k * (y z - y x)
  let e := w.v z - w.rotating y z x
  have hm := w.contraction (convex_Ioi t) (Ioi_subset_Ioi ht)
  have he₁ := hm ha (ha.trans_le hx) hx
  have he₂ := hm (ha.trans_le (hx.trans hxz)) (ha.trans_le ((hx.trans hxz).trans hz)) hz
  have he : e ^ 2 ≤ 8 * (w.energy a - w.energy (8 * a)) :=
    (w.rotation_bound ht ha hy hx hxz hz).trans (by linarith)
  have hv : w.u x * sin d = e - w.v z + w.v x * cos d := by
    unfold e rotating
    rw [show k * (y x - y z) = -d by unfold d; ring, sin_neg, cos_neg]
    ring
  have h₃ : (w.u x * sin d) ^ 2 ≤
      3 * (e ^ 2 + w.v z ^ 2 + (w.v x * cos d) ^ 2) := by
    rw [hv]
    nlinarith only [sq_nonneg (e + w.v z), sq_nonneg (e - w.v x * cos d),
      sq_nonneg (w.v z + w.v x * cos d)]
  have h₄ : (w.v x * cos d) ^ 2 ≤ w.v x ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (cos_sq_le_one d)
  have h₅ : w.u x ^ 2 ≤ w.energy a :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans he₁
  have h₆ := mul_nonneg (sub_nonneg.mpr h₅) (sub_nonneg.mpr (sin_sq_le_one d))
  have h₇ := hm (ha.trans_le hx) (ha.trans_le ((hx.trans hxz).trans hz)) (hxz.trans hz)
  change w.energy a * sin d ^ 2 ≤ _
  change w.energy (8 * a) ≤ w.u x ^ 2 + w.v x ^ 2 at h₇
  linarith

theorem integrated_energy (ht : 0 ≤ t) (ha : t < a) (hx : a ≤ x)
    (hxz : x ≤ z) (hz : z ≤ 8 * a) :
    (∫ r in x..z, w.v r ^ 2) ≤ 2 * a * (w.energy a - w.energy (8 * a)) := by
  have ha₀ := ht.trans_lt ha
  have hpos (r : ℝ) (hr : r ∈ Icc x z) : t < r := ha.trans_le (hx.trans hr.1)
  have hu : ContinuousOn (fun r => w.v r ^ 2) (Icc x z) :=
    fun r hr => ((w.dv (hpos r hr) (ht.trans_lt (hpos r hr))).continuousAt.pow 2
      ).continuousWithinAt
  have hd (r : ℝ) (hr : r ∈ Icc x z) :
      HasDerivAt (fun r => -(2 * a) * w.energy r) (8 * a * w.v r ^ 2 / r) r := by
    exact ((w.denergy (hpos r hr) (ht.trans_lt (hpos r hr))).const_mul
      (-(2 * a))).congr_deriv (by ring)
  have hc : ContinuousOn (fun r => 8 * a * w.v r ^ 2 / r) (Icc x z) :=
    (continuousOn_const.mul hu).div continuousOn_id (fun _ hr => (ht.trans_lt (hpos _ hr)).ne')
  have hi := hc.intervalIntegrable_of_Icc hxz (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxz
    (f := fun r => -(2 * a) * w.energy r)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun _ hr => hd _ (Ioo_subset_Icc_self hr)) hi
  refine (intervalIntegral.integral_mono_on hxz (hu.intervalIntegrable_of_Icc hxz) hi ?_).trans ?_
  · intro r hr
    rw [le_div_iff₀ (ht.trans_lt (hpos r hr)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hr.2.trans hz) (sq_nonneg _)
  · rw [he]
    have hm := w.contraction (convex_Ioi t) (Ioi_subset_Ioi ht)
    have h₁ := hm ha (ha.trans_le hx) hx
    have h₂ := hm (ha.trans_le (hx.trans hxz)) (ha.trans_le ((hx.trans hxz).trans hz)) hz
    nlinarith

end Wave

/-- Lower bound with an explicit constant, including the transition
between small phases and rapid oscillations. -/
theorem sin_average {d : ℝ} (hd : 0 ≤ d) :
    min 1 (d ^ 2) / 36 ≤ ∫ k in (1 : ℝ)..2, sin (k * d) ^ 2 := by
  have hi : IntervalIntegrable (fun k => sin (k * d) ^ 2) volume 1 2 :=
    (by fun_prop : Continuous (fun k => sin (k * d) ^ 2)).intervalIntegrable _ _
  rcases le_or_gt d (11 / 10) with h | h
  · have hl (k : ℝ) (hk : k ∈ Icc (1 : ℝ) 2) : d ^ 2 / 36 ≤ sin (k * d) ^ 2 := by
      have h₀ : d ≤ k * d := le_mul_of_one_le_left hd hk.1
      have h₁ : k * d ≤ 11 / 5 := (mul_le_mul_of_nonneg_right hk.2 hd).trans (by linarith)
      have h₂ : (k * d) ^ 2 ≤ 5 := by nlinarith [hd.trans h₀]
      have h₃ : d / 6 ≤ sin (k * d) := by
        have h₄ := mul_le_mul_of_nonneg_left h₂ (hd.trans h₀)
        linarith [sin_ge_sub_cube (hd.trans h₀)]
      nlinarith [pow_le_pow_left₀ (by positivity) h₃ 2]
    have he := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
      intervalIntegrable_const hi hl
    rw [intervalIntegral.integral_const, smul_eq_mul] at he
    linarith [min_le_right (1 : ℝ) (d ^ 2)]
  · have hd₀ : 0 < d := by linarith
    let f (k : ℝ) := k / 2 - sin (2 * (k * d)) / (4 * d)
    have hf (k : ℝ) : HasDerivAt f (sin (k * d) ^ 2) k := by
      refine (((hasDerivAt_id' k).div_const 2).fun_sub
        ((((hasDerivAt_id' k).mul_const d).const_mul 2).sin.div_const (4 * d))).congr_deriv ?_
      rw [cos_two_mul']
      field_simp
      nlinarith [sin_sq_add_cos_sq (k * d)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 : ℝ) ≤ 2)
      (f := f) (fun k _ => (hf k).continuousAt.continuousWithinAt) (fun k _ => hf k) hi]
    refine le_trans (div_le_div_of_nonneg_right (min_le_left (1 : ℝ) (d ^ 2))
      (by norm_num : (0 : ℝ) ≤ 36)) ?_
    unfold f
    field_simp
    linarith [sin_le_one (2 ^ 2 * d), neg_one_le_sin (2 * d)]

/-- The extension below a only serves to make the auxiliary coordinate
continuous on the whole line. -/
def optical (g : ℝ → ℝ) (a r : ℝ) : ℝ :=
  ∫ u in a..r, 1 / g (max a u)

def length (g : ℝ → ℝ) (a : ℝ) : ℝ := ∫ u in 2 * a..4 * a, 1 / g u

private theorem Speed.floor_cont (hg : Speed g t) (ha : t < a) :
    Continuous (fun x => 1 / g (max a x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx := ha.trans_le (le_max_left a x)
  have hc : ContinuousAt (fun r => max a r) x := by fun_prop
  exact continuousAt_const.div ((hg.diff hx).continuousAt.comp hc) (hg.pos hx).ne'

theorem Speed.optical_cont (hg : Speed g t) (ha : t < a) :
    Continuous (optical g a) :=
  intervalIntegral.continuous_primitive (hg.floor_cont ha).intervalIntegrable a

theorem Speed.optical_deriv (hg : Speed g t) (ha : t < a) {r : ℝ} (hr : a ≤ r) :
    HasDerivAt (optical g a) (1 / g r) r := by
  have hc := hg.floor_cont ha
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a r)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [max_eq_right hr] at hd
  exact hd

theorem Speed.optical_mono (hg : Speed g t) (ha : t < a) :
    MonotoneOn (optical g a) (Ici a) :=
  mono_of_deriv (convex_Ici a) fun _ hr => ⟨_, hg.optical_deriv ha hr,
    (one_div_pos.mpr (hg.pos (ha.trans_le hr))).le⟩

theorem Speed.length_eq (hg : Speed g t) (ha : t < a) :
    length g a = optical g a (4 * a) - optical g a (2 * a) := by
  have ha₀ := hg.radius_pos ha
  have h₁ : 2 * a ≤ 4 * a := by linarith
  have hd (x : ℝ) (hx : x ∈ Icc (2 * a) (4 * a)) :=
    hg.optical_deriv ha (show a ≤ x by linarith [hx.1])
  have hc : ContinuousOn (fun x => 1 / g x) (Icc (2 * a) (4 * a)) := by
    intro x hx
    have hu : t < x := by linarith [hx.1]
    exact (continuousAt_const.div (hg.diff hu).continuousAt (hg.pos hu).ne').continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h₁ (hg.optical_cont ha).continuousOn
    (fun _ hx => hd _ (Ioo_subset_Icc_self hx)) (hc.intervalIntegrable_of_Icc h₁)

/-- A loss function depending only on the geometry and k. -/
def loss (g : ℝ → ℝ) (a k : ℝ) : ℝ :=
  (∫ x in a..2 * a, ∫ z in 4 * a..8 * a,
    sin (k * (optical g a z - optical g a x)) ^ 2) / (140 * a ^ 2)

private theorem param_int {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ} {a b : ℝ}
    (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ y in a..b, f x y) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

private theorem int_swap {f : ℝ → ℝ → ℝ} {a b c d : ℝ} (h : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y :=
  intervalIntegral_intervalIntegral_swap
    ((h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))

theorem Speed.loss_cont (hg : Speed g t) (ha : t < a) : Continuous (loss g a) := by
  have hc := hg.optical_cont ha
  unfold loss
  apply Continuous.div_const
  apply param_int
  simp only [Function.uncurry_def]
  apply param_int
  simp only [Function.uncurry_def]
  fun_prop

theorem loss_nonneg (ha : 0 < a) (g : ℝ → ℝ) (k : ℝ) : 0 ≤ loss g a k := by
  unfold loss
  apply div_nonneg _ (by positivity)
  apply intervalIntegral.integral_nonneg (by linarith)
  intro x _
  exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

theorem Wave.annulus_loss (w : Wave g k (Ioi t)) (hg : Speed g t) (ha : t < a) :
    w.energy a * loss g a k ≤ w.energy a - w.energy (8 * a) := by
  have h := hg.radius_pos ha
  have hc := hg.optical_cont ha
  let f (x z : ℝ) := sin (k * (optical g a z - optical g a x)) ^ 2
  let L := w.energy a - w.energy (8 * a)
  have hL : 0 ≤ L := sub_nonneg.mpr (w.contraction (convex_Ioi t)
    (Ioi_subset_Ioi hg.start) ha (by show t < 8 * a; linarith) (by linarith))
  have hi {l u : ℝ} (hl : a ≤ l) (hu : l ≤ u) :
      IntervalIntegrable (fun r => w.v r ^ 2) volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hu
    intro r hr
    have hr' := ha.trans_le (hl.trans hr.1)
    exact ((w.dv hr' (hg.radius_pos hr')).continuousAt.pow 2).continuousWithinAt
  have h₁ : a ≤ 2 * a := by linarith
  have h₂ : 4 * a ≤ 8 * a := by linarith
  have hx := hi le_rfl h₁
  have hz := hi (by linarith) h₂
  have he (x : ℝ) (hu : x ∈ Icc a (2 * a)) :
      w.energy a * (∫ z in 4 * a..8 * a, f x z) ≤
      106 * a * L + 16 * a * w.v x ^ 2 := by
    have hf : Continuous (fun z => w.energy a * f x z) := by unfold f; fun_prop
    have hb : ∀ z ∈ Icc (4 * a) (8 * a), w.energy a * f x z ≤
        (25 * L + 4 * w.v x ^ 2) + 3 * w.v z ^ 2 :=
      fun z hv => w.pointwise_loss hg.start ha
        (fun _ hr => hg.optical_deriv ha hr.1) hu.1 (by linarith [hu.2, hv.1]) hv.2
    have hn := intervalIntegral.integral_mono_on h₂ (hf.intervalIntegrable _ _)
      (intervalIntegrable_const.add (hz.const_mul 3)) hb
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (hz.const_mul 3), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hn
    have hu' := w.integrated_energy hg.start ha (by linarith) h₂ le_rfl
    unfold L at *
    linarith
  have hf : Continuous (fun x => ∫ z in 4 * a..8 * a, f x z) := by
    apply param_int
    simp only [Function.uncurry_def, f]
    fun_prop
  have hn := intervalIntegral.integral_mono_on h₁
    ((continuous_const.mul hf).intervalIntegrable _ _)
    (intervalIntegrable_const.add (hx.const_mul (16 * a))) he
  simp only [Pi.mul_apply] at hn
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const (hx.const_mul (16 * a)), intervalIntegral.integral_const_mul (16 * a),
    intervalIntegral.integral_const, smul_eq_mul] at hn
  have hu := w.integrated_energy hg.start ha le_rfl h₁ (by linarith)
  unfold loss
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine hn.trans ?_
  unfold L at *
  nlinarith only [mul_le_mul_of_nonneg_left hu h.le, mul_nonneg (sq_nonneg a) hL]

theorem Speed.loss_average (hg : Speed g t) (ha : t < a) :
    min 1 (length g a ^ 2) / 1260 ≤ ∫ k in (1 : ℝ)..2, loss g a k := by
  have h := hg.radius_pos ha
  have hc := hg.optical_cont ha
  let f (k x z : ℝ) := sin (k * (optical g a z - optical g a x)) ^ 2
  let c := min 1 (length g a ^ 2) / 36
  have h₁ : a ≤ 2 * a := by linarith
  have h₂ : 4 * a ≤ 8 * a := by linarith
  have h₃ : 2 * a ≤ 4 * a := by linarith
  have hl (x : ℝ) (hx : x ∈ Icc a (2 * a)) (z : ℝ) (hz : z ∈ Icc (4 * a) (8 * a)) :
      c ≤ ∫ k in (1 : ℝ)..2, f k x z := by
    let d := optical g a z - optical g a x
    have hm := hg.optical_mono ha
    have hh : 0 ≤ length g a := by
      rw [hg.length_eq ha]
      exact sub_nonneg.mpr (hm h₁ (h₁.trans h₃) h₃)
    have hd : length g a ≤ d := by
      rw [hg.length_eq ha]
      exact sub_le_sub (hm (h₁.trans h₃) ((h₁.trans h₃).trans hz.1) hz.1)
        (hm hx.1 h₁ hx.2)
    exact le_trans (div_le_div_of_nonneg_right
      (min_le_min_left 1 (pow_le_pow_left₀ hh hd 2)) (by norm_num))
      (sin_average (hh.trans hd))
  have hz (x : ℝ) (hx : x ∈ Icc a (2 * a)) :
      4 * a * c ≤ ∫ k in (1 : ℝ)..2, ∫ z in 4 * a..8 * a, f k x z := by
    have hi : Continuous (fun z => ∫ k in (1 : ℝ)..2, f k x z) := by
      apply param_int
      simp only [Function.uncurry_def, f]
      fun_prop
    have he := intervalIntegral.integral_mono_on (μ := volume) h₂ intervalIntegrable_const
      (hi.intervalIntegrable _ _) (hl x hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at he
    rw [int_swap (f := fun k z => f k x z) (by simp only [Function.uncurry_def, f]; fun_prop)]
    linarith
  have hi : Continuous (fun x => ∫ k in (1 : ℝ)..2, ∫ z in 4 * a..8 * a, f k x z) := by
    apply param_int
    simp only [Function.uncurry_def]
    apply param_int
    simp only [Function.uncurry_def, f]
    fun_prop
  have he := intervalIntegral.integral_mono_on (μ := volume) h₁ intervalIntegrable_const
    (hi.intervalIntegrable _ _) hz
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  have ht : Continuous (Function.uncurry (fun k x => ∫ z in 4 * a..8 * a, f k x z)) := by
    simp only [Function.uncurry_def]
    apply param_int
    simp only [Function.uncurry_def, f]
    fun_prop
  unfold loss
  rw [intervalIntegral.integral_div, int_swap ht, le_div_iff₀ (by positivity)]
  unfold c at he
  linarith

end HawkingRadiation.Transfer
