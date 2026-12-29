import HawkingRadiation.HeatLeadSeries
import HawkingRadiation.HeatLeadPlanck

/-! # Heat and Planck ordering for continuous speeds

Positive speeds and a nonnegative continuous increment suffice to
construct all the finite-interval interpolation paths. The half-line
comparison only needs the spectral representation and Planck
integrability for the two endpoint densities.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

open Volterra

variable {a b x : ℝ} {v w : ℝ → ℝ}

private theorem normalize {P Q : Coeff} {C D : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x)
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (h₁ : ∀ r ∈ Icc a b, 0 ≤ v r) (h₂ : ∀ r ∈ Icc a b, 0 ≤ w r)
    (h : Bounds a b 1 (sqrt x * b^2) C D P Q)
    (he : ∀ θ ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc a b, P θ r = blend v w θ r / r^2)
    (hf : ∀ θ ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc a b, Q θ r = x * blend v w θ r * r^2) :
    ∃ U F : Coeff, ContinuousOn (Function.uncurry U) (rect a b) ∧
      ContinuousOn (Function.uncurry F) (rect a b) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, Lead a b (blend v w θ) (U θ) (F θ) x := by
  let L := sol b 1 (sqrt x * b^2) P Q
  let M := sol b (sqrt x * b^2) 1 Q P
  let U := fun θ r => L θ r / M θ a
  let F := fun θ r => M θ r / M θ a
  have hn (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) 1) : 0 < M θ a :=
    h.swap.sol_pos ht (left_mem_Icc.mpr hab)
  have hc : ContinuousOn (fun p : ℝ × ℝ => M p.1 a) (rect a b) :=
    h.swap.sol_continuous.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hp => ⟨hp.1,left_mem_Icc.mpr hab⟩)
  have hU : ContinuousOn (Function.uncurry U) (rect a b) :=
    h.sol_continuous.div hc (fun _ hp => (hn _ hp.1).ne')
  have hF : ContinuousOn (Function.uncurry F) (rect a b) :=
    h.swap.sol_continuous.div hc (fun _ hp => (hn _ hp.1).ne')
  refine ⟨U,F,hU,hF,?_⟩
  intro θ ht
  have hpos := hn θ ht
  have hblend : ContinuousOn (blend v w θ) (Icc a b) :=
    hv.add (continuousOn_const.mul hw)
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hblend
  have hm : MapsTo (fun r => (θ,r)) (Icc a b) (rect a b) := fun _ hr => ⟨ht,hr⟩
  refine ⟨ha,hab,hx,?_,?_,hU.comp (continuous_const.prodMk continuous_id).continuousOn hm,
    hF.comp (continuous_const.prodMk continuous_id).continuousOn hm,?_,?_,div_self hpos.ne',?_⟩
  · intro r hr
    exact add_nonneg (h₁ r (Ioo_subset_Icc_self hr))
      (mul_nonneg ht.1 (h₂ r (Ioo_subset_Icc_self hr)))
  · exact ⟨max 0 V,le_max_left _ _,fun r hr => (le_abs_self _).trans
      ((hV r (Ioo_subset_Icc_self hr)).trans (le_max_right _ _))⟩
  · intro r hr
    apply ((h.derivative ht hr).div_const (M θ a)).congr_deriv
    rw [he θ ht r (Ioo_subset_Icc_self hr)]
    unfold F M
    ring
  · intro r hr
    apply ((h.swap.derivative ht hr).div_const (M θ a)).congr_deriv
    rw [hf θ ht r (Ioo_subset_Icc_self hr)]
    unfold U L
    ring
  · change M θ b / M θ a = sqrt x * b^2 * (L θ b / M θ a)
    rw [show M θ b = _ from h.swap.terminal ht hab,
      show L θ b = _ from h.terminal ht hab]
    ring

private theorem fixed_energy (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x)
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (h₁ : ∀ r ∈ Icc a b, 0 ≤ v r) (h₂ : ∀ r ∈ Icc a b, 0 ≤ w r) :
    ∃ U F : Coeff, ContinuousOn (Function.uncurry U) (rect a b) ∧
      ContinuousOn (Function.uncurry F) (rect a b) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, Lead a b (blend v w θ) (U θ) (F θ) x := by
  let R := fun r => (projIcc a b hab r).val
  have hr (r : ℝ) : R r ∈ Icc a b := (projIcc a b hab r).property
  have hc : Continuous R := continuous_subtype_val.comp continuous_projIcc
  have hu : Continuous (v ∘ R) := hv.comp_continuous hc hr
  have hz : Continuous (w ∘ R) := hw.comp_continuous hc hr
  let S := fun p : ℝ × ℝ => v (R p.2) + p.1*w (R p.2)
  have hs : Continuous S := (hu.comp continuous_snd).add
    (continuous_fst.mul (hz.comp continuous_snd))
  let P := fun θ r => S (θ,r) / (R r)^2
  let Q := fun θ r => x * S (θ,r) * (R r)^2
  have hP : Continuous (Function.uncurry P) := hs.div ((hc.comp continuous_snd).pow 2)
    (fun p => (sq_pos_of_pos (ha.trans_le (hr p.2).1)).ne')
  have hQ : Continuous (Function.uncurry Q) :=
    (continuous_const.mul hs).mul ((hc.comp continuous_snd).pow 2)
  have hS (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) 1) (r : ℝ) : 0 ≤ S (θ,r) :=
    add_nonneg (h₁ _ (hr r)) (mul_nonneg ht.1 (h₂ _ (hr r)))
  have hb := ha.trans_le hab
  obtain ⟨C,D,h⟩ := exists_bounds (a := a) (b := b) zero_lt_one
    (show 0 < sqrt x * b^2 by positivity) hP hQ
    (fun θ ht r _ => div_nonneg (hS θ ht r) (sq_nonneg _))
    (fun θ ht r _ => mul_nonneg (mul_nonneg hx.le (hS θ ht r)) (sq_nonneg _))
  apply normalize ha hab hx hv hw h₁ h₂ h
  · intro θ _ r hr
    simp [P,S,R,projIcc_of_mem hab hr,blend]
  · intro θ _ r hr
    simp [Q,S,R,projIcc_of_mem hab hr,blend]

/-- Existence on every finite interval for a full linear interpolation
of nonnegative continuous inverse speeds. -/
theorem exists_path (ha : 0 < a) (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (h₁ : ∀ r ∈ Icc a b, 0 ≤ v r) (h₂ : ∀ r ∈ Icc a b, 0 ≤ w r) :
    ∃ U Q, Path a b v w U Q := by
  have hex (x : ℝ) : ∃ U F : Coeff, 0 < x →
      ContinuousOn (Function.uncurry U) (rect a b) ∧
      ContinuousOn (Function.uncurry F) (rect a b) ∧
      ∀ θ ∈ Icc (0:ℝ) 1, Lead a b (blend v w θ) (U θ) (F θ) x := by
    by_cases hx : 0 < x
    · obtain ⟨U,F,h⟩ := fixed_energy ha hab hx hv hw h₁ h₂
      exact ⟨U,F,fun _ => h⟩
    exact ⟨0,0,fun h => (hx h).elim⟩
  choose U Q h using hex
  exact ⟨fun θ r x => U x θ r,fun θ r x => Q x θ r,hw,h₂,
    fun θ ht x hx => (h x hx).2.2 θ ht,fun x hx => (h x hx).1,fun x hx => (h x hx).2.1⟩

theorem Represents.diagonal_le (h : Represents a v K) (ha : 0 < a)
    (hv : ContinuousOn v (Ici a)) (hp : ∀ r ∈ Ici a, 0 ≤ v r) (hx : 0 < x) :
    laplace K x ≤ 1/(sqrt x * a^2) := by
  obtain ⟨f,q,hd,he⟩ := h x hx
  let B := fun n : ℕ => a + n
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left ha.le) tendsto_natCast_atTop_atTop
  choose U Q hpath using fun n => exists_path (w := fun _ => 0) ha
    (show a ≤ B n from le_add_of_nonneg_right (by positivity)) (hv.mono Icc_subset_Ici_self)
    continuousOn_const (fun _ hr => hp _ hr.1) (fun _ _ => le_rfl)
  rw [← he]
  apply hd.wall_le (U := fun n r => U n 0 r x) (Q := fun n r => Q n 0 r x) hB
  intro n
  have hu := (hpath n).solutions 0 ⟨le_rfl,zero_le_one⟩ x hx
  unfold blend at hu
  simpa using hu

/-- Wall comparison with the finite leads constructed and removed.
The remaining input is precisely the half-line spectral representation
for the two endpoint speeds and integrability of the Planck averages. -/
theorem continuous_speed_order {v₁ v₂ N₁ N₂ : ℝ → ℝ} (ha : 0 < a)
    (hc₁ : ContinuousOn v₁ (Ici a)) (hc₂ : ContinuousOn v₂ (Ici a))
    (hv : ∀ r ∈ Ici a, 0 < v₁ r) (hle : ∀ r ∈ Ici a, v₁ r ≤ v₂ r)
    (h₁ : Represents a v₁ (diagonal N₁)) (h₂ : Represents a v₂ (diagonal N₂))
    (hi : IntegrableOn (fun k => N₁ k * weight k) (Ioi 0))
    (hj : IntegrableOn (fun k => N₂ k * weight k) (Ioi 0)) :
    (∀ u : ℝ, 0 < u → diagonal N₁ u ≤ diagonal N₂ u) ∧
      (∫ k in Ioi 0, N₁ k * weight k) ≤ ∫ k in Ioi 0, N₂ k * weight k := by
  let B := fun n : ℕ => a + n
  have hB : Tendsto B atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left ha.le) tendsto_natCast_atTop_atTop
  choose U Q hpath using fun n => exists_path (w := fun r => v₂ r-v₁ r) ha
    (show a ≤ B n from le_add_of_nonneg_right (by positivity)) (hc₁.mono Icc_subset_Ici_self)
    ((hc₂.sub hc₁).mono Icc_subset_Ici_self)
    (fun _ hr => (hv _ hr.1).le) (fun _ hr => sub_nonneg.mpr (hle _ hr.1))
  apply lead_planck_order hB hpath (fun _ hr => hv _ hr.le) h₁ _ hi hj
  simpa only [add_sub_cancel] using h₂

end HawkingRadiation.Heat
