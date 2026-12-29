import HawkingRadiation.LeadingPassage

/-! # Removing the model's inner interval

After a single difference in energy the remaining right-hand diagonal
is bounded. A small delay can therefore be removed without any rate
relative to the receding cut.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat Heat.Slab

def model (d : ℝ) (M : ℝ → ℝ) (z : Step) (x : ℝ) :=
  incrementRoot z x + diff z (fun y => M y - flat d y) x

variable {a d B θ x : ℝ} {Φ G : ℝ → ℝ → ℝ} {S M : ℝ → ℝ}

theorem Split.model_cm (w : Split a d B θ Φ G S M) (z : Step) : CM (model d M z) :=
  (free_transform z).cm.plus (w.larger.difference z)

theorem Split.model_cap (w : Split a d B θ Φ G S M) (z : Step) (hx : 0 < x) :
    model d M z x ∈ Icc 0 (incrementRoot z x + θ*amount B) := by
  refine ⟨w.model_cm z [] x hx,add_le_add le_rfl ?_⟩
  exact (sub_le_self _ (w.larger [] _ (add_pos hx z.property))).trans (w.upper x hx)

theorem Split.free_lower (w : Split a d B θ Φ G S M) (q : Probe) :
    q.apply free ≤ q.eval (model d M q.z) := by
  rw [← q.free_eval]
  apply q.eval_mono (free_transform q.z).cm (w.model_cm _)
  simp only [model,add_sub_cancel_left]
  exact w.larger.difference _

/-- Select the positive portion of a resolvent test whose two energies
are separated by the slow slab. -/
def slab (hB : 0 < B) : Probe :=
  ⟨slow hB,spread hB,⟨high B,high_pos hB⟩,low B/2,1/8,half_pos (low_pos hB),by norm_num⟩

theorem Split.strict_lower (w : Split a d B θ Φ G S M) (hB : 0 < B) (hθ : 0 ≤ θ) :
    (slab hB).apply free + θ*amount B/4 ≤ (slab hB).eval (model d M (slab hB).z) := by
  let q := slab hB
  let E := fun y => M y - flat d y
  have he : CM E := w.larger
  have h₀ : 0 < q.x := q.energy
  have h₁ : E (low B+q.z.val) ≤ θ*amount B*(1/128) :=
    (he.decreases (high_pos hB) (by
      change high B ≤ low B + high B
      exact le_add_of_nonneg_left (low_pos hB).le)).trans w.highBound
  have h₂ : E (high B+q.z.val) ≥ 0 := he [] _ (add_pos (high_pos hB) q.z.property)
  have h₃ : E (low B) ≥ θ*amount B*(1/2) := w.gain
  have h₄ : E (high B) ≤ θ*amount B*(1/128) := w.highBound
  have h₅ : diff q.z E q.x ≤ θ*amount B :=
    (sub_le_self _ (he [] _ (add_pos h₀ q.z.property))).trans (w.upper _ h₀)
  have hx : q.x + q.l.val = low B := add_halves _
  have hx' : low B + q.h.val = high B := by
    change low B + (high B - low B) = high B
    ring
  have hw : θ*amount B/4 ≤ q.eval (diff q.z E) := by
    refine le_trans ?_ (Trials.test_linear q.l q.h (he.difference q.z) h₀ q.c)
    rw [win,hx,hx']
    change _ ≤ diff q.z E (low B) - diff q.z E (high B) - 1/8 * diff q.z E q.x
    unfold diff at h₅ ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_nonneg hθ (amount_pos hB).le]
  change q.apply free + _ ≤ q.eval (model d M q.z)
  rw [← q.free_eval,add_comm,← le_sub_iff_add_le]
  have hi := Trials.test_sub q.l q.h (w.model_cm q.z) (free_transform q.z).cm q.energy
    q.clip_cont.continuousOn
  simp only [model,add_sub_cancel_left] at hi
  exact hw.trans_eq hi


namespace Sequence

variable {J : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
  {Φ G K : ℕ → ℝ → ℝ → ℝ} {S M : ℕ → ℕ → ℝ → ℝ} (s : Sequence J D Φ G K S M B θ)

def outer (M : ℕ → ℕ → ℝ → ℝ) (q : Probe) (p : ℕ × ℕ) :=
  model (dyad p.1) (M p.1 p.2) q.z

include s

theorem limit_model (q : Probe) (hx : 0 < x) :
    Tendsto (fun p => passed Φ S q p x - outer M q p x) successive (𝓝 0) := by
  have ht := difference_limit (F := fun p : ℕ × ℕ => S p.1 p.2)
    (G := fun p => M p.1 p.2) s.correction q.z hx
  have hu := (flat_difference q.z hx).comp (iterated_fst (φ := (atTop : Filter ℕ)))
  have he : Tendsto (fun p => diff q.z (S p.1 p.2) x-outer M q p x) successive (𝓝 0) := by
    have hh := ht.add (hu.sub_const (incrementRoot q.z x))
    rw [sub_self,add_zero] at hh
    apply hh.congr'
    filter_upwards with p
    simp only [Function.comp_apply,outer,model,diff]
    ring
  have hd : Tendsto (fun p => delay (Φ p.2) (dyad p.1) x) successive (𝓝 1) := by
    have hl := ((tendsto_const_nhds (x := 1)).div (s.small _ hx) one_ne_zero).pow 2
    simpa only [one_div,delay,Pi.div_def,inv_one,one_pow] using hl
  have hb : ∀ᶠ p in successive, outer M q p x ∈ Icc 0 (incrementRoot q.z x + θ*amount B) := by
    apply eventually_iterated.mpr
    filter_upwards [s.splitting] with j hj
    filter_upwards [hj] with n hn
    exact hn.model_cap _ hx
  have hl := hd.sub_const 1
  rw [sub_self] at hl
  have hh := (hd.mul he).add (bounded_product hl hb)
  rw [mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards with p
  unfold passed
  ring

theorem test_limit (q : Probe) :
    Tendsto (fun p => q.eval (passed Φ S q p) - q.eval (outer M q p)) successive (𝓝 0) := by
  have hs : ∀ᶠ p in successive, Split (dyad (J p.2)) (dyad p.1) B θ (Φ p.2) (G p.2)
      (S p.1 p.2) (M p.1 p.2) := eventually_iterated.mpr s.splitting
  exact Trials.test_weak (F := passed Φ S q) (G := outer M q)
    q.l q.h q.clip_cont.continuousOn q.energy
    (hs.mono fun _ h => h.passed.mul (h.reflected.difference _))
    (hs.mono fun _ h => h.model_cm _)
    ⟨_,hs.mono fun _ h => (h.model_cap q.z q.energy).2⟩
    (fun _ hx => s.limit_model q hx)

theorem lower (q : Probe) {r : ℝ} (hb : ∀ᶠ p in successive, r ≤ q.eval (outer M q p)) :
    Lower (fun n => q.apply (Heat.diagonal (D n))) r := by
  intro y hy
  let ε := (r-y)/3
  have hp : 0 < ε := by unfold ε; linarith
  have h₁ := (s.test_limit q).eventually_const_lt (neg_lt_zero.mpr hp)
  obtain ⟨j,hj⟩ := (eventually_iterated.mp ((hb.and h₁).and (s.sampled q hp))).exists
  filter_upwards [hj] with n hn
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hn
  unfold ε at h₂ h₃
  linarith only [hy,h₁,h₂,h₃]

theorem free_floor (q : Probe) : Lower (fun n => q.apply (Heat.diagonal (D n))) (q.apply free) := by
  apply s.lower
  apply eventually_iterated.mpr
  filter_upwards [s.splitting] with j hj
  filter_upwards [hj] with n hn
  exact hn.free_lower q

theorem slab_floor (hB : 0 < B) (hθ : 0 ≤ θ) :
    Lower (fun n => (slab hB).apply (Heat.diagonal (D n)))
      ((slab hB).apply free + θ*amount B/4) := by
  apply s.lower
  apply eventually_iterated.mpr
  filter_upwards [s.splitting] with j hj
  filter_upwards [hj] with n hn
  exact hn.strict_lower hB hθ

end Sequence
end HawkingRadiation.Leading
