import HawkingRadiation.MatchedError

/-! # From a denominator estimate to an integrated inner correction -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

def responseBound (b σ : ℝ) (C : ℝ → ℝ) (k : ℝ) :=
  low (2*(cut b)^4) (2*cut b*Outer.first k) (linearSize σ k) (C k) +
    high (2*(cut b)^4) (linearSize σ k) (k/σ)

theorem tame_response {σ : ℝ} {C : ℝ → ℝ} (hc : Tame C) : Tame (responseBound b σ C) := by
  have hL := tame_linearSize σ
  have hF : Tame Outer.first :=
    (Tame.var.pow 2).add ((((Tame.const 16).mul (Tame.var.pow 2)).add
      (Tame.const 3)).mul (Tame.const _))
  have hg := (Tame.const (2*cut b)).mul hF
  have hx := Tame.var.div σ
  exact (hc.add ((((Tame.const _).mul (hc.add hL)).add hg).mul (hc.add hL))).add
    (((Tame.const _).mul (hx.pow 2)).add (hL.mul hx))

/-- The assumptions separate the geometric and scattering estimates from
integration. The scale and majorant depend only on the two floors and
the outer radius. -/
structure Control (e : Exterior) (t b δ σ : ℝ) (C : ℝ → ℝ) : Prop where
  positive : 0 < σ
  lapse : σ ≤ e.A 1
  shift_bound : |shift e t δ| ≤ 14/σ
  tame : Tame C
  bound : ∀ k, 0 < k → 0 ≤ C k
  ceiling : ∀ {k D N : ℝ}, 0 < k → ∀ w : Row e t b k D N, N ∈ Ioc (0:ℝ) 2 →
    D ∈ Ioc (0:ℝ) (2*(cut b)^4) ∧ D-N = D*(1-w.d)
  small : ∀ {k D N : ℝ}, 0 < k → ∀ w : Row e t b k D N, N ∈ Ioc (0:ℝ) 2 →
    k*t ≤ σ → |1-w.d - t*(loss k/e.A 1) - Inner.drift (e.A 1) (shift e t δ) k *
      t^2 * log (1/t)| ≤ C k*t^2

namespace Control

variable {σ : ℝ} {C : ℝ → ℝ} (g : Control e t b δ σ C)
    (h : Profile e α β b δ μ) (hs : e.τ = 4*π*t) (ha : t*cut b ≤ 1)
include g h hs ha

theorem pointwise (hk : 0 < k) (w : Row e t b k D N)
    (v : WallSolution (t*μ) (t*cut b) k N) :
    |D-N-t*(loss k/e.A 1) - Inner.drift (e.A 1) (shift e t δ) k *
      t^2 * log (1/t)| ≤ responseBound b σ C k*t^2 := by
  have ht := h.time hs
  have ht' := (h.inside hs).le.trans ha
  have hn := h.density_mem hs hk v
  obtain ⟨hd,hg⟩ := g.ceiling hk w hn
  have hl := correction_bound g.positive g.lapse g.shift_bound hk ht ht'
  rw [sub_sub,responseBound]
  refine spectrum_error ht ht' hk g.positive hd hn (h.density_estimate hs hk ha v)
    hg hl (g.bound k hk) ?_
  intro hc
  rw [← sub_sub]
  exact g.small hk w hn hc

end Control

end HawkingRadiation.Matched
