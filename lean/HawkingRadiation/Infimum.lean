import HawkingRadiation.Expansion

/-! # From competitors to infima at an exact temperature

Strictly better competitors suffice for the lower bound. No existence
of a minimizer, compactness of the whole class, or continuity of the
power as a function of the geometry is assumed.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

def powers (P : Exterior → ℝ) (τ : ℝ) : Set ℝ :=
  {p | ∃ e, Layer.Smooth e ∧ e.τ = τ ∧ P e = p}

def leastPower (P : Exterior → ℝ) (τ : ℝ) := sInf (powers P τ)

structure Competitor (P : Exterior → ℝ) (e : ℕ → Exterior) : Prop where
  cold : Tendsto (fun n => (e n).τ) atTop (𝓝[>] 0)
  cheaper : ∀ n, P (e n) < P (reference (e n).τ)

def SequentialComparison (P : Exterior → ℝ) : Prop :=
  ∀ e, Competitor P e → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Lower (fun n => (P (e (φ n))-P (reference (e (φ n)).τ))/(e (φ n)).τ^2) 0

variable {P Q : Exterior → ℝ} {e : ℕ → Exterior} {x σ κ γ : ℝ}

theorem reference_mem (P : Exterior → ℝ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), P (reference τ) ∈ powers P τ := by
  filter_upwards [reference_temperature] with τ hτ
  exact ⟨reference τ,reference_smooth τ,hτ,rfl⟩

theorem Competitor.subseq (c : Competitor P e) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Competitor P (e ∘ φ) :=
  ⟨c.cold.comp hφ,fun n => c.cheaper (φ n)⟩

/-- The comparison does not require the competitors to be smooth. -/
theorem SequentialComparison.uniform_all (h : SequentialComparison P) (hx : x < 0) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ e : Exterior, e.τ = τ →
      P (reference τ) + x*τ^2 ≤ P e := by
  by_contra hn
  have hf : ∃ᶠ τ in 𝓝[>] (0:ℝ), ∃ e : Exterior, e.τ = τ ∧
      P e < P (reference τ) + x*τ^2 := by
    intro hh
    apply hn
    filter_upwards [hh] with τ hτ e ht
    exact le_of_not_gt fun h' => hτ ⟨e,ht,h'⟩
  obtain ⟨τ,hτ,hh⟩ := exists_seq_forall_of_frequently hf
  choose e ht hp using hh
  have hc : Competitor P e := by
    refine ⟨?_,?_⟩
    · simp only [ht]
      exact hτ
    intro n
    rw [ht]
    exact (hp n).trans_le (add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg hx.le (sq_nonneg _)))
  obtain ⟨φ,_,hl⟩ := h e hc
  obtain ⟨n,hn⟩ := (hl x hx).exists
  rw [lt_div_iff₀ (pow_pos (e (φ n)).temperature.1 2), ht] at hn
  linarith only [hn,hp (φ n)]

theorem SequentialComparison.uniform (h : SequentialComparison P) (hx : x < 0) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ e, Layer.Smooth e → e.τ = τ →
      P (reference τ) + x*τ^2 ≤ P e :=
  (h.uniform_all hx).mono fun _ hh e _ => hh e

theorem SequentialComparison.floor (h : SequentialComparison P) (hx : x < 0)
    (hle : ∀ e, Layer.Smooth e → P e ≤ Q e) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ),
      P (reference τ) + x*τ^2 ≤ leastPower Q τ ∧ leastPower Q τ ≤ Q (reference τ) := by
  filter_upwards [h.uniform hx, reference_mem Q] with τ hh hr
  have hb : ∀ p ∈ powers Q τ, P (reference τ) + x*τ^2 ≤ p := by
    rintro _ ⟨e,he,ht,rfl⟩
    exact (hh e he ht).trans (hle e he)
  exact ⟨le_csInf ⟨_,hr⟩ hb, csInf_le ⟨_,fun _ => hb _⟩ hr⟩

/-- Only the angular contribution on the specified reference family
needs an upper bound. Elsewhere positivity is sufficient. -/
theorem SequentialComparison.transfer (h : SequentialComparison P)
    (hle : ∀ e, Layer.Smooth e → P e ≤ Q e)
    (ha : Tendsto (fun τ => (Q (reference τ)-P (reference τ))/τ^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun τ => (leastPower Q τ-P (reference τ))/τ^2) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := exists_between hy
    filter_upwards [h.floor hz' hle,self_mem_nhdsWithin] with τ hh hτ
    exact hz.trans_le ((le_div_iff₀ (pow_pos (show 0 < τ from hτ) 2)).mpr
      (by linarith only [hh.1]))
  · intro y hy
    filter_upwards [h.floor (by norm_num : (-1:ℝ) < 0) hle, ha.eventually_lt_const hy]
      with τ hh hu
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (sub_le_sub hh.2 (le_refl (P (reference τ)))) (sq_nonneg _)) hu

theorem SequentialComparison.both (h : SequentialComparison P)
    (hle : ∀ e, Layer.Smooth e → P e ≤ Q e)
    (ha : Tendsto (fun τ => (Q (reference τ)-P (reference τ))/τ^2) (𝓝[>] 0) (𝓝 0))
    (hr : Expansion (P ∘ reference) σ κ γ) :
    Expansion (leastPower P) σ κ γ ∧ Expansion (leastPower Q) σ κ γ := by
  refine ⟨hr.transfer (h.transfer (fun _ _ => le_rfl) ?_),hr.transfer (h.transfer hle ha)⟩
  simp only [sub_self, zero_div]
  exact tendsto_const_nhds

end HawkingRadiation
