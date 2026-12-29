import HawkingRadiation.Geometry

/-! # A comparison principle for a moving interval

Maximise the tilted objective over both the radius and the auxiliary
charge. At a positive tilt the maximum must lie at the outer radius.
This dispenses with differentiating a supremum, even at a tie. -/

open Filter Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Envelope

variable {a b d u r B ε : ℝ} {F : ℝ → ℝ → ℝ} {p q : ℝ → ℝ}

theorem partial_nonneg (hu : 0 < u) (hub : u ≤ b)
    (hmax : ∀ w ∈ Icc 0 b, p w ≤ p u) (hd : HasDerivAt p d u) : 0 ≤ d := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE u))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)]
    with w hw hw₀
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax w ⟨le_of_lt hw₀, (le_of_lt hw).trans hub⟩))
    (sub_nonpos.mpr (le_of_lt hw))

theorem tilted_growth (hd : HasDerivAt p d r) (hd₀ : 0 ≤ d) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, p r + ε * r < p s + ε * s := by
  have ht := (hd.fun_add ((hasDerivAt_id' r).const_mul ε)).tendsto_slope
  filter_upwards [self_mem_nhdsWithin,
    (ht.mono_left (nhdsGT_le_nhdsNE r)).eventually_const_lt
      (show 0 < d + ε * 1 by linarith)] with s hs h
  rw [slope_def_field] at h
  rw [lt_div_iff₀ (sub_pos.mpr (show r < s from hs)), zero_mul, sub_pos] at h
  exact h

private theorem active_growth (he : 0 < ε) (h : u ≤ p r) (hp : ContinuousAt p r)
    (hd : u = p r → ∃ d, HasDerivAt (fun s => F s (p s)) d r ∧ 0 ≤ d) :
    ∀ᶠ s in 𝓝[>] r, p s ≤ u → F r u + ε * r < F s (p s) + ε * s := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨d, h₁, h₂⟩ := hd h
    filter_upwards [tilted_growth h₁ h₂ he] with s hs _
    rwa [h]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hp.eventually_const_lt h)] with s hs ht
    exact False.elim ((not_lt.mpr ht) hs)

/-- If both upper constraints are active, both paths must pass the test.
The third path keeps the charge fixed. -/
theorem trial (he : 0 < ε) (hu : 0 < u) (hp : u ≤ p r) (hq : u ≤ q r)
    (hpc : ContinuousAt p r) (hqc : ContinuousAt q r)
    (h₀ : ∃ d, HasDerivAt (fun s => F s u) d r ∧ 0 ≤ d)
    (h₁ : u = p r → ∃ d, HasDerivAt (fun s => F s (p s)) d r ∧ 0 ≤ d)
    (h₂ : u = q r → ∃ d, HasDerivAt (fun s => F s (q s)) d r ∧ 0 ≤ d) :
    ∀ᶠ s in 𝓝[>] r, ∃ w ∈ Icc 0 (min (p s) (max 0 (q s))),
      F r u + ε * r < F s w + ε * s := by
  obtain ⟨_, hder, hpos⟩ := h₀
  filter_upwards [tilted_growth hder hpos he, active_growth he hp hpc h₁,
    active_growth he hq hqc h₂, mem_nhdsWithin_of_mem_nhds
      (hpc.eventually_const_lt (hu.trans_le hp)), mem_nhdsWithin_of_mem_nhds
      (hqc.eventually_const_lt (hu.trans_le hq))] with s hst hsp hsq hps hqs
  rw [max_eq_right hqs.le]
  rcases le_total u (min (p s) (q s)) with h | h
  · exact ⟨u, ⟨hu.le, h⟩, hst⟩
  refine ⟨_, ⟨le_min hps.le hqs.le, le_rfl⟩, ?_⟩
  rcases le_total (p s) (q s) with hpq | hqp
  · rw [min_eq_left hpq] at h ⊢
    exact hsp h
  · rw [min_eq_right hqp] at h ⊢
    exact hsq h

private theorem scale (h : u ∈ Icc (0 : ℝ) b) :
    ∃ t ∈ Icc (0 : ℝ) 1, t * b = u := by
  rcases (h.1.trans h.2).eq_or_lt with h₀ | h₀
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [zero_mul]; exact h.1.antisymm (h.2.trans h₀.ge)⟩
  exact ⟨u / b, ⟨div_nonneg h.1 h₀.le, (div_le_one h₀).mpr h.2⟩, div_mul_cancel₀ _ h₀.ne'⟩

/-- Compare any feasible starting value with an upper bound at the outer edge. -/
theorem compare (hab : a ≤ b) (hpa : ∀ r ∈ Icc a b, 0 ≤ p r)
    (hc : ContinuousOn (fun z : ℝ × ℝ => F z.1 (z.2 * p z.1)) (Icc a b ×ˢ Icc 0 1))
    (hg : ∀ r ∈ Ico a b, ∀ w ∈ Icc 0 (p r), (∀ v ∈ Icc 0 (p r), F r v ≤ F r w) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] r, ∃ v ∈ Icc 0 (p s), F r w + ε * r < F s v + ε * s)
    (hu : u ∈ Icc 0 (p a)) (hb : ∀ w ∈ Icc 0 (p b), F b w ≤ B) :
    F a u ≤ B := by
  have tilted : ∀ ε : ℝ, 0 < ε → F a u + ε * a ≤ B + ε * b := by
    intro ε he
    let T (z : ℝ × ℝ) := F z.1 (z.2 * p z.1) + ε * z.1
    have hcT : ContinuousOn T (Icc a b ×ˢ Icc 0 1) :=
      hc.add (continuousOn_const.mul continuousOn_fst)
    have hne : (Icc a b ×ˢ Icc (0 : ℝ) 1).Nonempty :=
      ⟨(a,0), ⟨le_rfl, hab⟩, le_rfl, zero_le_one⟩
    obtain ⟨⟨r,t⟩, ⟨hr,ht⟩, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hcT
    change r ∈ Icc a b at hr
    change t ∈ Icc (0 : ℝ) 1 at ht
    have hw : t * p r ∈ Icc (0 : ℝ) (p r) :=
      ⟨mul_nonneg ht.1 (hpa r hr), mul_le_of_le_one_left (hpa r hr) ht.2⟩
    have hm : ∀ s ∈ Icc a b, ∀ w ∈ Icc 0 (p s),
        F s w + ε * s ≤ F r (t * p r) + ε * r := by
      intro s hs w hws
      obtain ⟨t', ht', rfl⟩ := scale hws
      exact hM (show (s,t') ∈ Icc a b ×ˢ Icc (0 : ℝ) 1 from ⟨hs,ht'⟩)
    have hrb : r = b := by
      by_contra h
      have hr' := hr.2.lt_of_ne h
      have hnear := hg r ⟨hr.1, hr'⟩ _ hw
        (fun v hv => le_of_add_le_add_right (hm r hr v hv)) ε he
      have hl : ∀ᶠ s in 𝓝[>] r, r < s := self_mem_nhdsWithin
      have hu' : ∀ᶠ s in 𝓝[>] r, s < b := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr')
      obtain ⟨s, ⟨hs, hs'⟩, w, hw', hlt⟩ := ((hl.and hu').and hnear).exists
      exact (hm s ⟨hr.1.trans hs.le, hs'.le⟩ w hw').not_gt hlt
    subst r
    exact (hm a ⟨le_rfl, hab⟩ u hu).trans (add_le_add_left (hb _ hw) _)
  have hc₀ : Tendsto (fun ε : ℝ => B + ε * b - ε * a) (𝓝[>] 0) (𝓝 (B + 0*b - 0*a)) := by
    exact ((tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const b))).sub (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const a)))
  simp only [zero_mul, add_zero, sub_zero] at hc₀
  apply ge_of_tendsto hc₀
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact le_sub_iff_add_le.mpr (tilted ε he)

end HawkingRadiation.Envelope
