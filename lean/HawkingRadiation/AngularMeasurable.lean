import HawkingRadiation.AngularEnds

/-! # Measurability of angular boundary forms

No choice of asymptotic phase is involved. Both energies are pointwise
limits of measured finite-radius data on the positive frequency axis. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

variable {e : Exterior} {Λ w : ℝ}

abbrev Family (e : Exterior) (Λ : ℝ) := ∀ w : ℝ, Mode e Λ w

structure Measured (X : Family e Λ) : Prop where
  u : ∀ r, 1 < r → Measurable (fun w => (X w).u r)
  q : ∀ r, 1 < r → Measurable (fun w => (X w).q r)

theorem measured_basis (e : Exterior) (Λ a b : ℝ) : Measured (basis e Λ a b) :=
  ⟨fun _ hr => (basis_continuous e Λ a b hr).1.measurable,
    fun _ hr => (basis_continuous e Λ a b hr).2.measurable⟩

def combine (X Y : Family e Λ) (a b : ℝ → ℝ) : Family e Λ :=
  fun w => (X w).mix (Y w) (a w) (b w)

theorem Measured.combine {X Y : Family e Λ} (hx : Measured X) (hy : Measured Y)
    {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measured (Angular.combine X Y a b) :=
  ⟨fun _ hr => (ha.mul (hx.u _ hr)).add (hb.mul (hy.u _ hr)),
    fun _ hr => (ha.mul (hx.q _ hr)).add (hb.mul (hy.q _ hr))⟩

def innerEnergy (X : Family e Λ) (w : ℝ) :=
  (Ioi (0:ℝ)).indicator (fun z => (𝓝[>] (1:ℝ)).limUnder (X z).left) w

def outerEnergy (X : Family e Λ) (w : ℝ) :=
  (Ioi (0:ℝ)).indicator (fun z => atTop.limUnder (X z).right) w

theorem inner_limit (X : Family e Λ) (hw : 0 < w) :
    Tendsto (X w).left (𝓝[>] 1) (𝓝 (innerEnergy X w)) := by
  obtain ⟨_,he⟩ := (X w).horizon_limit hw
  rw [innerEnergy,indicator_of_mem (show w ∈ Ioi (0:ℝ) from hw),he.limUnder_eq]
  exact he

theorem outer_limit (X : Family e Λ) (hw : 0 < w) :
    Tendsto (X w).right atTop (𝓝 (outerEnergy X w)) := by
  obtain ⟨_,he⟩ := (X w).infinity_limit hw
  rw [outerEnergy,indicator_of_mem (show w ∈ Ioi (0:ℝ) from hw),he.limUnder_eq]
  exact he

private lemma measurable_endpoint {F : ℝ → ℝ → ℝ} {a : Filter ℝ} [a.NeBot]
    {r : ℕ → ℝ} (hr : ∀ n, 1 < r n) (ht : Tendsto r atTop a)
    (hm : ∀ r, 1 < r → Measurable (fun w => F w r))
    (hf : ∀ w, 0 < w → ∃ b, Tendsto (F w) a (𝓝 b)) :
    Measurable ((Ioi (0:ℝ)).indicator (fun w => a.limUnder (F w))) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n => (Ioi (0:ℝ)).indicator (fun w => F w (r n)))
    (fun n => (hm _ (hr n)).indicator measurableSet_Ioi) (tendsto_pi_nhds.mpr ?_)
  intro w
  by_cases hw : w ∈ Ioi (0:ℝ)
  · obtain ⟨b,hb⟩ := hf w hw
    simp only [indicator_of_mem hw,hb.limUnder_eq]
    exact hb.comp ht
  · simp only [indicator_of_notMem hw]
    exact tendsto_const_nhds

variable {X : Family e Λ}

theorem Measured.inner (h : Measured X) : Measurable (innerEnergy X) := by
  let r (n : ℕ) := 1+1/(n+1:ℝ)
  have hr (n : ℕ) : 1 < r n := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto r atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall hr⟩
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  refine measurable_endpoint (F := fun w => (X w).left)
    hr ht ?_ (fun _ hw => (X _).horizon_limit hw)
  intro s hs
  exact (((h.q s hs).div_const _).pow_const 2).add
    ((measurable_id.pow_const 2).mul ((h.u s hs).pow_const 2))

theorem Measured.outer (h : Measured X) : Measurable (outerEnergy X) := by
  let r (n : ℕ) := 2+(n:ℝ)
  have hr (n : ℕ) : 1 < r n := by unfold r; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have ht : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  refine measurable_endpoint (F := fun w => (X w).right)
    hr ht ?_ (fun _ hw => (X _).infinity_limit hw)
  intro s hs
  exact ((((h.u s hs).const_mul _).add ((h.q s hs).div_const _)).pow_const 2).add
    ((measurable_id.pow_const 2).mul (((h.u s hs).const_mul _).pow_const 2))

end HawkingRadiation.Angular
