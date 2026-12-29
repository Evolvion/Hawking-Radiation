import HawkingRadiation.HeatLead
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Finite-lead variation and comparison

Integrate the Wronskian for two different speeds before taking the
parameter derivative. This only uses continuity of the interpolating
solutions in the speed parameter, and no differentiability in energy.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

variable {a b x θ η : ℝ} {v w : ℝ → ℝ} {u q u' q' : ℝ → ℝ}

/-- The linear interpolation has speed v + θ w. -/
def blend (v w : ℝ → ℝ) (θ r : ℝ) := v r + θ*w r

def cross (w u q u' q' : ℝ → ℝ) (x r : ℝ) :=
  w r * (q r * q' r / r^2 - x*r^2*u r*u' r)

theorem cross_continuous (hw : ContinuousOn w (Icc a b))
    (h : Lead a b (blend v w θ) u q x) (h' : Lead a b (blend v w η) u' q' x) :
    ContinuousOn (cross w u q u' q' x) (Icc a b) := by
  have hn : ∀ r ∈ Icc a b, r^2 ≠ 0 := fun _ hr => (sq_pos_of_pos (h.radius hr)).ne'
  exact hw.mul (((h.cQ.mul h'.cQ).div (continuousOn_id.pow 2) hn).sub
    (((continuousOn_const.mul (continuousOn_id.pow 2)).mul h.cU).mul h'.cU))

theorem cross_identity (hw : ContinuousOn w (Icc a b))
    (h : Lead a b (blend v w θ) u q x) (h' : Lead a b (blend v w η) u' q' x) :
    u' a - u a = (η-θ) * ∫ r in a..b, cross w u q u' q' x r := by
  let W := fun r => u r * q' r - u' r * q r
  have hc : ContinuousOn W (Icc a b) := (h.cU.mul h'.cQ).sub (h'.cU.mul h.cQ)
  have hd : ∀ r ∈ Ioo a b, HasDerivAt W ((η-θ) * cross w u q u' q' x r) r := by
    intro r hr
    apply (((h.dU r hr).fun_mul (h'.dQ r hr)).fun_sub
      ((h'.dU r hr).fun_mul (h.dQ r hr))).congr_deriv
    unfold blend cross
    ring
  have hi : IntervalIntegrable (fun r => (η-θ)*cross w u q u' q' x r) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.order]
    exact continuousOn_const.mul (cross_continuous hw h h')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.order hc hd hi
  rw [intervalIntegral.integral_const_mul] at he
  rw [he]
  unfold W
  rw [h.start,h'.start,h.terminal,h'.terminal]
  ring

private theorem parametric {F : ℝ → ℝ → ℝ}
    (h : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ Icc a b))
    (hab : a ≤ b) (ht : θ ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun η => ∫ r in a..b, F η r) θ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  have he : ∀ᶠ η in 𝓝 θ, η ∈ Icc (0:ℝ) 1 := Icc_mem_nhds ht.1 ht.2
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := F θ) (fun _ => C)
  · filter_upwards [he] with η hη
    rw [uIoc_of_le hab]
    exact (h.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun r => (η,r)) (Ioc a b) _ from fun _ hr =>
        ⟨hη,Ioc_subset_Icc_self hr⟩)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [he] with η hη
    rw [uIoc_of_le hab]
    exact Eventually.of_forall fun r hr => hC (η,r) ⟨hη,Ioc_subset_Icc_self hr⟩
  · exact intervalIntegrable_const
  · rw [uIoc_of_le hab]
    refine Eventually.of_forall fun r hr => ?_
    have hc : ContinuousOn (fun η => F η r) (Icc 0 1) :=
      h.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => ⟨hu,Ioc_subset_Icc_self hr⟩)
    exact hc.continuousAt he

/-- A family of exact solutions along the interpolation, continuous
jointly in the interpolation parameter and radius at fixed energy. -/
structure Path (a b : ℝ) (v w : ℝ → ℝ) (U Q : ℝ → ℝ → ℝ → ℝ) : Prop where
  direction : ContinuousOn w (Icc a b)
  nonneg : ∀ r ∈ Icc a b, 0 ≤ w r
  solutions : ∀ θ ∈ Icc (0:ℝ) 1, Family a b (blend v w θ) (U θ) (Q θ)
  contU : ∀ x, 0 < x → ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 x) (Icc 0 1 ×ˢ Icc a b)
  contQ : ∀ x, 0 < x → ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2 x) (Icc 0 1 ×ˢ Icc a b)

variable {U Q : ℝ → ℝ → ℝ → ℝ}

def variation (a b : ℝ) (w : ℝ → ℝ) (U Q : ℝ → ℝ → ℝ → ℝ) (θ x : ℝ) :=
  ∫ r in a..b, w r * kernel (U θ) (Q θ) r x

namespace Path

variable (h : Path a b v w U Q)

include h

theorem derivative (ht : θ ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    HasDerivAt (fun η => U η a x) (variation a b w U Q θ x) θ := by
  have H := h.solutions θ (Ioo_subset_Icc_self ht) x hx
  let F := fun η => cross w (fun r => U θ r x) (fun r => Q θ r x)
    (fun r => U η r x) (fun r => Q η r x) x
  have hc : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
    have hm : MapsTo (@Prod.snd ℝ ℝ) (Icc (0:ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ hr => hr.2
    have hn : ∀ p : ℝ × ℝ, p ∈ Icc (0:ℝ) 1 ×ˢ Icc a b → p.2^2 ≠ 0 :=
      fun _ hp => (sq_pos_of_pos (H.radius hp.2)).ne'
    exact (h.direction.comp continuousOn_snd hm).mul
      ((((H.cQ.comp continuousOn_snd hm).mul (h.contQ x hx)).div
        (continuousOn_snd.pow 2) hn).sub (((continuousOn_const.mul
          (continuousOn_snd.pow 2)).mul (H.cU.comp continuousOn_snd hm)).mul (h.contU x hx)))
  have he : variation a b w U Q θ x = ∫ r in a..b, F θ r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le H.order]
    intro r hr
    have hr' := H.radius hr
    have hq : 0 < Q θ r x := H.flux_pos hr
    unfold F cross kernel Z deficit admittance
    field_simp
  rw [he,hasDerivAt_iff_tendsto_slope]
  apply ((parametric hc H.order ht).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with η hη hI
  have hne : η ≠ θ := hη
  rw [slope_def_field]
  have hid := cross_identity h.direction H (h.solutions η hI x hx)
  change U η a x - U θ a x = (η-θ) * ∫ r in a..b, F η r at hid
  rw [hid, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

end Path

theorem delta_integral {F : ℝ → ℝ → ℝ} (hab : a ≤ b)
    (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (l : Steps) (hx : 0 < x) :
    delta l (fun y => ∫ r in a..b, F r y) x = ∫ r in a..b, delta l (F r) x := by
  induction l generalizing x with
  | nil => rfl
  | cons h t ih =>
    have hi (y : ℝ) (hy : 0 < y) : IntervalIntegrable (fun r => delta t (F r) y) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact delta_continuous t hy hc
    simp_rw [delta_cons]
    rw [intervalIntegral.integral_sub (hi x hx) (hi _ (add_pos hx h.property)),
      ih hx, ih (add_pos hx h.property)]

namespace Path

variable (h : Path a b v w U Q)

include h

theorem variation_cm (ht : θ ∈ Icc (0:ℝ) 1) :
    CM (variation a b w U Q θ) := by
  let F := fun r y => w r * kernel (U θ) (Q θ) r y
  have H := h.solutions θ ht
  have hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b) := by
    intro y hy
    have hu := H y hy
    exact h.direction.mul ((continuousOn_const.div (continuousOn_id.pow 2)
      (fun _ hr => (sq_pos_of_pos (hu.radius hr)).ne')).mul
        ((hu.cQ.mul hu.cQ).mul hu.deficit_continuous))
  intro l x hx
  have hab := (H 1 zero_lt_one).order
  unfold variation
  rw [delta_integral (F := F) hab hc l hx]
  exact intervalIntegral.integral_nonneg hab fun r hr =>
    ((H.kernel_cm hr).scale (h.nonneg r hr)) l x hx

/-- Finite-lead comparison in a form closed under arbitrary pointwise
limits. The derivative in the interpolation parameter is derived above. -/
theorem order : CM (fun x => U 1 a x - U 0 a x) := by
  intro l x hx
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have ha := left_mem_Icc.mpr (h.solutions 0 h₀ 1 zero_lt_one).order
  let F := fun θ => delta l (U θ a) x
  have hd (θ : ℝ) (ht : θ ∈ Ioo (0:ℝ) 1) :
      HasDerivAt F (delta l (variation a b w U Q θ) x) θ :=
    delta_deriv (F := fun θ => U θ a) l hx (fun _ hy => h.derivative ht hy)
  have hm : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · apply delta_continuous (F := fun θ => U θ a) l hx
      intro y hy
      exact (h.contU y hy).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => ⟨hu,ha⟩)
    · rw [interior_Icc]
      exact fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro θ ht
      rw [(hd θ ht).deriv]
      exact h.variation_cm (Ioo_subset_Icc_self ht) l x hx
  rw [delta_sub]
  exact sub_nonneg.mpr (hm h₀ ⟨zero_le_one,le_rfl⟩ zero_le_one)

end Path

/-- The order survives removal of the leads as soon as the two
wall resolvents converge pointwise at all positive energies. -/
theorem resolvent_limit {A B : ℝ → ℝ} {a b : ℕ → ℝ} {v w : ℕ → ℝ → ℝ}
    {U Q : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ n, Path (a n) (b n) (v n) (w n) (U n) (Q n))
    (hA : ∀ x, 0 < x → Tendsto (fun n => U n 0 (a n) x) atTop (𝓝 (A x)))
    (hB : ∀ x, 0 < x → Tendsto (fun n => U n 1 (a n) x) atTop (𝓝 (B x))) :
    CM (fun x => B x - A x) :=
  CM.limit (F := fun n x => U n 1 (a n) x - U n 0 (a n) x)
    (Eventually.of_forall fun n => (h n).order) (fun x hx => (hB x hx).sub (hA x hx))

end HawkingRadiation.Heat
