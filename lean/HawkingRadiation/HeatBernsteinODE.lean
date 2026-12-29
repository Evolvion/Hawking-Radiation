import HawkingRadiation.HeatBernstein

/-! # Sign propagation for a finite interval

The scalar sign test is needed only at negative values. At those values,
the highest unknown finite difference in a product has the favorable sign.
The lower differences are controlled by induction.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

variable {a b : ℝ} {f : ℝ → ℝ}

theorem forward_nonneg (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (ha : 0 ≤ f a) (hd : ∀ r ∈ Ioo a b, f r < 0 → ∃ d, HasDerivAt f d r ∧ 0 ≤ d) :
    0 ≤ f b := by
  by_contra! h
  have hn := hc.neg
  have hp := last_contact hab hn hn (neg_nonpos.mpr ha) (neg_pos.mpr h)
    (fun _ _ he => he.le) (by
      intro r hr hr'
      obtain ⟨d,hD,hp⟩ := hd r hr (neg_pos.mp hr')
      exact ⟨_,hD.neg,neg_nonpos.mpr hp⟩)
  exact (neg_pos.mpr h).not_ge hp

theorem backward_nonneg (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hb : 0 ≤ f b) (hd : ∀ r ∈ Ioo a b, f r < 0 → ∃ d, HasDerivAt f d r ∧ d ≤ 0) :
    0 ≤ f a := by
  have hn : ContinuousOn (fun r => f (-r)) (Icc (-b) (-a)) :=
    hc.comp continuous_neg.continuousOn (fun r hr => ⟨by linarith [hr.2],by linarith [hr.1]⟩)
  have he := forward_nonneg (neg_le_neg hab) hn (by simpa using hb) (by
    intro r hr hr'
    obtain ⟨d,hD,hp⟩ := hd (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ hr'
    exact ⟨_, hD.comp r (hasDerivAt_id' r).neg, by linarith⟩)
  simpa using he

variable {F : ℝ → ℝ → ℝ}

theorem propagate_backward {l : Steps} {x : ℝ} (hx : 0 < x)
    (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (hb : 0 ≤ delta l (F b) x)
    (hd : ∀ r ∈ Ioo a b, ∃ p : ℝ → ℝ, Rising l.length p ∧ (∀ y, 0 < y → 0 ≤ p y) ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y, 0 < y → HasDerivAt (fun s => F s y) (p y * F r y - c) r)
    (hi : ∀ r ∈ Icc a b, Below l.length (F r)) :
    ∀ r ∈ Icc a b, 0 ≤ delta l (F r) x := by
  intro r hr
  apply backward_nonneg (f := fun s => delta l (F s) x) hr.2
    ((delta_continuous l hx hc).mono (Icc_subset_Icc_left hr.1)) hb
  intro s hs hs'
  have hu : s ∈ Ioo a b := ⟨hr.1.trans_lt hs.1,hs.2⟩
  obtain ⟨p,hp,hpos,c,hc',hD⟩ := hd s hu
  refine ⟨_, delta_deriv (F := F) (G := fun y => p y * F s y - c) l hx hD, ?_⟩
  rw [delta_sub]
  exact sub_nonpos.mpr ((product_nonpos l hx hp (hi s (Ioo_subset_Icc_self hu))
    hpos hs'.le).trans (CM.const hc' l x hx))

theorem below_all (h : ∀ l : Steps, (∀ r ∈ Icc a b, Below l.length (F r)) →
    ∀ x, 0 < x → ∀ r ∈ Icc a b, 0 ≤ delta l (F r) x) :
    ∀ r ∈ Icc a b, CM (F r) := by
  have hi (n : ℕ) : ∀ r ∈ Icc a b, Below n (F r) := by
    induction n with
    | zero => exact fun _ _ _ hl => (Nat.not_lt_zero _ hl).elim
    | succ n ih =>
      intro r hr l hl x hx
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|he
      · exact h l (he.symm ▸ ih) x hx r hr
      exact ih r hr l he x hx
  intro r hr l
  exact hi _ r hr l l.length.lt_succ_self

theorem linear_backward (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (hb : CM (F b))
    (hd : ∀ r ∈ Ioo a b, ∃ p : ℝ → ℝ, Bernstein p ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y, 0 < y → HasDerivAt (fun s => F s y) (p y * F r y - c) r) :
    ∀ r ∈ Icc a b, CM (F r) := by
  apply below_all
  intro l hi x hx
  apply propagate_backward hx hc (hb l x hx) _ hi
  intro r hr
  obtain ⟨p,hp,h⟩ := hd r hr
  exact ⟨p,fun t m _ => hp.2 t m,hp.1,h⟩

theorem linear_forward (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (ha : CM (F a))
    (hd : ∀ r ∈ Ioo a b, ∃ p : ℝ → ℝ, Bernstein p ∧
      ∀ y, 0 < y → HasDerivAt (fun s => F s y) (-(p y * F r y)) r) :
    ∀ r ∈ Icc a b, CM (F r) := by
  apply below_all
  intro l hi x hx r hr
  apply forward_nonneg (f := fun s => delta l (F s) x) hr.1
    ((delta_continuous l hx hc).mono (Icc_subset_Icc_right hr.2)) (ha l x hx)
  intro s hs hs'
  have hu : s ∈ Ioo a b := ⟨hs.1,hs.2.trans_le hr.2⟩
  obtain ⟨p,hp,hD⟩ := hd s hu
  refine ⟨_, delta_deriv (F := F) (G := fun y => -(p y * F s y)) l hx hD, ?_⟩
  rw [delta_neg]
  exact neg_nonneg.mpr (product_nonpos l hx (fun h t _ => hp.2 h t)
    (hi s (Ioo_subset_Icc_self hu)) hp.1 hs'.le)

/-- The spatial Riccati equation with a square-root terminal value.
Subtracting the equations at energies x+h and x gives a linear equation
for their increment. Induct on the lengths of further differences. -/
theorem riccati_bernstein {v : ℝ → ℝ} (ha : 0 < a) (hv : ∀ r ∈ Ioo a b, 0 ≤ v r)
    (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ y, 0 < y → 0 ≤ F r y)
    (hb : ∀ y, 0 < y → F b y = sqrt y)
    (hd : ∀ r ∈ Ioo a b, ∀ y, 0 < y → HasDerivAt (fun s => F s y)
      (v r * ((F r y)^2-y) + (2/r) * F r y) r) :
    ∀ r ∈ Icc a b, Bernstein (F r) := by
  have hi (n : ℕ) : ∀ r ∈ Icc a b, Rising n (F r) := by
    induction n with
    | zero => exact fun _ _ _ _ hl => (Nat.not_lt_zero _ hl).elim
    | succ n ih =>
      intro r hr h l hl x hx
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|he
      · subst n
        apply propagate_backward (F := fun u => inc h (F u)) hx _ _ _ (fun u hu => ih u hu h) r hr
        · intro y hy
          exact (hc _ (add_pos hy h.property)).sub (hc y hy)
        · rw [delta_congr (g := inc h sqrt) l hx (by
            intro y hy
            rw [inc,inc,hb _ hy,hb _ (add_pos hy h.property)])]
          exact sqrt_bernstein.2 h l x hx
        · intro s hs
          have hs' := Ioo_subset_Icc_self hs
          have h₁ := ha.trans hs.1
          have h₂ := hv s hs
          have hh := ih s hs'
          let p := fun y => v s * (F s y + F s (y+h.val)) + 2/s
          refine ⟨p, ((hh.add (hh.shift h)).scale h₂).add (Rising.const _ _),
            ?_,v s*h.val, mul_nonneg h₂ h.property.le,?_⟩
          · intro y hy
            have h₃ := hf s hs' y hy
            have h₄ := hf s hs' _ (add_pos hy h.property)
            unfold p
            positivity
          · intro y hy
            apply ((hd s hs _ (add_pos hy h.property)).fun_sub (hd s hs y hy)).congr_deriv
            unfold p inc
            ring
      exact ih r hr h l he x hx
  exact fun r hr => ⟨hf r hr,fun h l => hi _ r hr h l l.length.lt_succ_self⟩

end HawkingRadiation.Heat
