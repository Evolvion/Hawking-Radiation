import HawkingRadiation.ProbeSupport
import HawkingRadiation.LeadingComparison

/-! # The two successive optical limits

The sampling radius goes to zero at fixed d. Only after comparing
with the exterior model is d taken to zero. This order of limits
keeps the mass of each intermediate transform under control.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat Heat.Slab

abbrev successive := iterated (atTop : Filter ℕ)

theorem small_of_iterated {f : ℕ → ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, |f j n| ≤ ε) :
    Tendsto (fun p : ℕ × ℕ => f p.1 p.2) successive (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  apply eventually_iterated.mpr
  filter_upwards [h _ (half_pos hε)] with j hj
  filter_upwards [hj] with n hn
  rw [Real.dist_eq,sub_zero]
  exact hn.trans_lt (half_lt_self hε)

theorem difference_limit {ι : Type*} {φ : Filter ι} {F G : ι → ℝ → ℝ}
    (hd : ∀ y, 0 < y → Tendsto (fun i => F i y-G i y) φ (𝓝 0))
    (z : Step) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => diff z (F i) x-diff z (G i) x) φ (𝓝 0) := by
  have hh := (hd _ hx).sub (hd _ (add_pos hx z.property))
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards with i
  unfold diff
  ring

theorem bounded_product {ι : Type*} {φ : Filter ι} {f g : ι → ℝ} {C : ℝ}
    (hf : Tendsto f φ (𝓝 0)) (hb : ∀ᶠ i in φ, g i ∈ Icc 0 C) :
    Tendsto (fun i => f i*g i) φ (𝓝 0) := by
  have hh := hf.abs.mul_const C
  rw [abs_zero,zero_mul] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [hb] with i hi
  rw [Function.comp_apply,abs_mul,abs_of_nonneg hi.1]
  exact mul_le_mul_of_nonneg_left hi.2 (abs_nonneg _)

variable {a d B θ x : ℝ} {Φ G : ℝ → ℝ → ℝ} {S M : ℝ → ℝ}

theorem Split.cap (w : Split a d B θ Φ G S M) (hx : 0 < x) (hφ : 1 ≤ Φ d x) :
    residual Φ G a d x ∈ Icc 0 (1/(sqrt x*d^2)) := by
  have ht : 0 ≤ G d x := w.diagonal [] x hx
  rw [residual,w.start _ hx]
  have hu : 0 < Φ d x := zero_lt_one.trans_le hφ
  exact ⟨by positivity, (mul_le_of_le_one_left ht
    (pow_le_one₀ (by positivity) ((div_le_one hu).mpr hφ))).trans (w.pole _ hx)⟩

theorem Split.cross (w : Split a d B θ Φ G S M) (ha : a ≤ d) (q : Probe) :
    q.eval (fun x => delay Φ d x * diff q.z S x) ≤ q.read (residual Φ G a d) := by
  have hh := w.passed.mul w.reflected
  exact (q.eval_mono (w.passed.mul (w.reflected.difference _)) (hh.difference _)
    (w.passed.delay_drop w.reflected _)).trans (q.read_mono hh
      (w.residualCM a (left_mem_Icc.mpr ha)) w.order)

structure Sequence (J : ℕ → ℕ) (D : ℕ → ℝ → ℝ)
    (Φ G K : ℕ → ℝ → ℝ → ℝ) (S M : ℕ → ℕ → ℝ → ℝ) (B θ : ℝ) : Prop where
  large : Tendsto J atTop atTop
  finite : ∀ n, FinitePower (D n)
  sample : Sample J D G K
  continuous : ∀ n b, dyad (J n) ≤ b → ContinuousOn (K n b) (Ioi 0)
  splitting : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    Split (dyad (J n)) (dyad j) B θ (Φ n) (G n) (S j n) (M j n)
  field : ∀ j n, j ≤ J n → ∀ x, 0 < x → 1 ≤ Φ n (dyad j) x
  small : ∀ x, 0 < x → Tendsto (fun p => Φ p.2 (dyad p.1) x) successive (𝓝 1)
  correction : ∀ x, 0 < x → Tendsto (fun p => S p.1 p.2 x - M p.1 p.2 x) successive (𝓝 0)

namespace Sequence

variable {J : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
  {Φ G K : ℕ → ℝ → ℝ → ℝ} {S M : ℕ → ℕ → ℝ → ℝ} (s : Sequence J D Φ G K S M B θ)
  {i : ℕ}

def wall (Φ G : ℕ → ℝ → ℝ → ℝ) (J : ℕ → ℕ) (i n : ℕ) :=
  residual (Φ n) (G n) (dyad (J n)) (dyad i)

def inner (Φ G : ℕ → ℝ → ℝ → ℝ) (i : ℕ) (p : ℕ × ℕ) :=
  residual (Φ p.2) (G p.2) (dyad p.1) (dyad i)

def passed (Φ : ℕ → ℝ → ℝ → ℝ) (S : ℕ → ℕ → ℝ → ℝ) (q : Probe) (p : ℕ × ℕ) (x : ℝ) :=
  delay (Φ p.2) (dyad p.1) x * diff q.z (S p.1 p.2) x

include s

theorem wall_cap (hi : ∀ᶠ n in atTop,
    Split (dyad (J n)) (dyad i) B θ (Φ n) (G n) (S i n) (M i n)) (hx : 0 < x) :
    ∀ᶠ n in atTop, wall Φ G J i n x ∈ Icc 0 (1/(sqrt x*(dyad i)^2)) := by
  filter_upwards [hi,s.large.eventually (eventually_ge_atTop i)] with n hn hj
  exact hn.cap hx (s.field i n hj x hx)

theorem sample_difference (hi : ∀ᶠ n in atTop,
    Split (dyad (J n)) (dyad i) B θ (Φ n) (G n) (S i n) (M i n)) (hx : 0 < x) :
    Tendsto (fun p => inner Φ G i p x - wall Φ G J i p.2 x) successive (𝓝 0) := by
  have hh := ((s.small x hx).pow 2).sub_const 1
  rw [one_pow,sub_self] at hh
  have hc : ∀ᶠ p in successive, wall Φ G J i p.2 x ∈ Icc 0 (1/(sqrt x*(dyad i)^2)) :=
    iterated_snd.eventually (s.wall_cap hi hx)
  apply (bounded_product hh hc).congr'
  filter_upwards [iterated_snd.eventually hi] with p hp
  rw [inner,wall,residual,residual,hp.start _ hx]
  simp only [div_pow,one_pow]
  ring

theorem read_difference (hi : ∀ᶠ n in atTop,
    Split (dyad (J n)) (dyad i) B θ (Φ n) (G n) (S i n) (M i n)) (q : Probe) :
    Tendsto (fun p => q.read (inner Φ G i p) - q.read (wall Φ G J i p.2)) successive (𝓝 0) := by
  have hw : ∀ᶠ n in atTop, CM (wall Φ G J i n) := by
    filter_upwards [hi,s.large.eventually (eventually_ge_atTop i)] with n hn hj
    exact hn.residualCM _ (left_mem_Icc.mpr (dyad_anti hj))
  refine Trials.test_weak (F := fun p => diff q.z (inner Φ G i p))
    (G := fun p => diff q.z (wall Φ G J i p.2)) q.l q.h q.clip_cont.continuousOn q.energy
    ?_ ?_ ?_ (fun _ hx => difference_limit (F := inner Φ G i)
      (G := fun p => wall Φ G J i p.2) (fun _ hy => s.sample_difference hi hy) _ hx)
  · apply eventually_iterated.mpr
    filter_upwards [eventually_ge_atTop i] with j hj
    filter_upwards [hi,s.large.eventually (eventually_ge_atTop j)] with n hn ha
    exact (hn.residualCM _ ⟨dyad_anti ha,dyad_anti hj⟩).difference _
  · exact iterated_snd.eventually (hw.mono fun _ h => h.difference _)
  · refine ⟨1/(sqrt q.x*(dyad i)^2),eventually_iterated.mpr (Eventually.of_forall fun _ => ?_)⟩
    filter_upwards [hw,s.wall_cap hi q.energy] with n hn hb
    exact (sub_le_self _ (hn [] _ (add_pos q.energy q.z.property))).trans hb.2


theorem sampled (q : Probe) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in successive, q.eval (passed Φ S q p) ≤ q.apply (Heat.diagonal (D p.2)) + ε := by
  apply eventually_iterated.mpr
  filter_upwards [s.splitting] with i hi
  have he := (s.read_difference hi q).eventually_const_lt (neg_lt_zero.mpr (half_pos hε))
  obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop i).and (eventually_iterated.mp he)).exists
  have ha := s.sample.compare s.large s.continuous s.finite q j (half_pos hε)
  filter_upwards [hi,hj',ha,s.large.eventually (eventually_ge_atTop j)] with n hn hu hv hw
  have h₁ := hn.cross (dyad_anti (hj.trans hw)) q
  have h₂ := q.read_mono (hn.residualCM _ ⟨dyad_anti hw,dyad_anti hj⟩)
    (s.sample.transform n _ (dyad_anti hw)).cm (hn.left _ ⟨dyad_anti hw,dyad_anti hj⟩)
  change -(ε/2) < q.read (inner Φ G i (j,n)) - q.read (wall Φ G J i n) at hu
  simp only [inner,wall] at hu
  exact h₁.trans (by linarith only [hu,h₂,hv])

end Sequence

end HawkingRadiation.Leading
