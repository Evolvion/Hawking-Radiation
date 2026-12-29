import HawkingRadiation.LeadingData

/-!
# Bernstein signs for the two scalar impedances

The quadratic and linear coefficients may vary with radius. Terminal
data may already be Bernstein functions. This lets a right lead be
joined to the left interval without a smoothness assumption at the join.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat

variable {a b x c : ℝ} {f g : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem cm_congr (hf : CM f) (he : ∀ y, 0 < y → f y = g y) : CM g := by
  intro l x hx
  rw [← delta_congr l hx he]
  exact hf l x hx

theorem bern_scale (hf : Bernstein f) (hc : 0 ≤ c) : Bernstein (fun y => c*f y) := by
  refine ⟨fun _ hy => mul_nonneg hc (hf.1 _ hy),?_⟩
  intro h l
  have hr : Rising (l.length+1) f := fun t m _ => hf.2 t m
  exact hr.scale hc h l l.length.lt_succ_self

theorem bern_add (hf : Bernstein f) (hg : Bernstein g) : Bernstein (fun y => f y + g y) := by
  refine ⟨fun _ hy => add_nonneg (hf.1 _ hy) (hg.1 _ hy),?_⟩
  intro h l
  have hr : Rising (l.length+1) f := fun t m _ => hf.2 t m
  have hs : Rising (l.length+1) g := fun t m _ => hg.2 t m
  exact hr.add hs h l l.length.lt_succ_self

theorem bern_congr (hf : Bernstein f) (he : ∀ y, 0 < y → f y = g y) : Bernstein g := by
  refine ⟨fun y hy => (hf.1 y hy).trans_eq (he y hy), fun h => cm_congr (hf.2 h) ?_⟩
  intro y hy
  rw [inc,inc,he y hy,he _ (add_pos hy h.property)]

theorem bern_reciprocal (hf : Bernstein f) (hp : ∀ y, 0 < y → 0 < f y) :
    CM (fun y => 1/f y) := by
  let G := fun _ : ℝ => fun y => 1/f y
  suffices hh : ∀ r ∈ Icc (0:ℝ) 1, CM (G r) from hh 0 (left_mem_Icc.mpr zero_le_one)
  apply below_all
  intro l ih x hx r hr
  have hb : Rising l.length f := fun t m _ => hf.2 t m
  obtain ⟨y,hy,hu⟩ := product_upper l hx hb (ih r hr)
  rw [delta_congr (g := fun _ => 1) l hx (by
    intro z hz; unfold G; rw [mul_one_div,div_self (hp z hz).ne'])] at hu
  exact nonneg_of_mul_nonneg_right ((CM.const zero_le_one l x hx).trans hu) (hp y hy)

/-- A terminal Bernstein condition is propagated towards smaller radii. -/
theorem right_riccati (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ y, 0 < y → 0 ≤ F r y)
    (hb : Bernstein (F b))
    (hd : ∀ r ∈ Ioo a b, ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ y, 0 < y → HasDerivAt (fun s => F s y)
        (A*(F r y)^2 + B*F r y - C*y) r) :
    ∀ r ∈ Icc a b, Bernstein (F r) := by
  have hi (n : ℕ) : ∀ r ∈ Icc a b, Rising n (F r) := by
    induction n with
    | zero => exact fun _ _ _ _ hl => (Nat.not_lt_zero _ hl).elim
    | succ n ih =>
      intro r hr h l hl x hx
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|he
      · subst n
        apply propagate_backward (F := fun u => inc h (F u)) hx _ (hb.2 h l x hx) _
          (fun u hu => ih u hu h) r hr
        · intro y hy
          exact (hc _ (add_pos hy h.property)).sub (hc y hy)
        intro s hs
        obtain ⟨A,B,C,hA,hB,hC,hd'⟩ := hd s hs
        have hs' := Ioo_subset_Icc_self hs
        have hh := ih s hs'
        let p := fun y => A*(F s y + F s (y+h.val)) + B
        refine ⟨p, ((hh.add (hh.shift h)).scale hA).add (Rising.const _ _),
          ?_, C*h.val, mul_nonneg hC h.property.le,?_⟩
        · intro y hy
          have h₃ := hf s hs' y hy
          have h₄ := hf s hs' _ (add_pos hy h.property)
          unfold p; positivity
        · intro y hy
          apply ((hd' _ (add_pos hy h.property)).fun_sub (hd' y hy)).congr_deriv
          unfold p inc
          ring
      exact ih r hr h l he x hx
  exact fun r hr => ⟨hf r hr,fun h l => hi _ r hr h l l.length.lt_succ_self⟩

/-- The left admittance is a reversed Riccati flow. -/
theorem left_riccati (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ y, 0 < y → 0 ≤ F r y)
    (ha : ∀ y, 0 < y → F a y = 0)
    (hd : ∀ r ∈ Ioo a b, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ y, 0 < y → HasDerivAt (fun s => F s y) (C*y-A*(F r y)^2) r) :
    ∀ r ∈ Icc a b, Bernstein (F r) := by
  have hz : Bernstein (fun _ => (0:ℝ)) :=
    ⟨fun _ _ => le_rfl,fun h l => Rising.const (l.length+1) 0 h l l.length.lt_succ_self⟩
  have hs : MapsTo (fun z => -z) (Icc (-b) (-a)) (Icc a b) :=
    fun z hz => ⟨by linarith [hz.2],by linarith [hz.1]⟩
  have hu : ∀ r ∈ Icc (-b) (-a), Bernstein (F (-r)) := by
    apply right_riccati (F := fun z => F (-z)) (fun _ hy =>
      (hc _ hy).comp continuous_neg.continuousOn hs) (fun _ hr => hf _ (hs hr))
    · rw [neg_neg]
      exact bern_congr hz (fun _ hy => (ha _ hy).symm)
    intro r hr
    obtain ⟨A,C,hA,hC,h⟩ := hd (-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
    refine ⟨A,0,C,hA,le_rfl,hC,?_⟩
    intro y hy
    refine ((h y hy).comp r (hasDerivAt_id' r).neg).congr_deriv ?_
    ring
  intro r hr
  simpa only [neg_neg] using hu (-r) ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩

end HawkingRadiation.Leading
