import HawkingRadiation.DensityCoreMatch
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Compactness of harmonic times on the fixed radial interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

open BoundedContinuousFunction

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {a ρ π₀ B : ℝ}

private def boundedTime (ρ π₀ : ℝ) (hρ : 60 ≤ ρ) (e : Exterior) :
    (Icc (101/100:ℝ) ρ) →ᵇ ℝ :=
  mkOfCompact ⟨fun x => harmonic ρ π₀ e x,continuousOn_iff_continuous_domRestrict.mp
    (harmonic_cont e π₀ hρ)⟩

private theorem harmonic_compact (ha : 0 < a) (hρ : 60 ≤ ρ) (π₀ : ℝ)
    (h : ∀ᶠ n in atTop, Floor ρ a (e n)) {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ (φ : ℕ → ℕ) (P : ℝ → ℝ), Tendsto φ atTop atTop ∧ (∀ n, p (φ n)) ∧
      ∀ x ∈ Icc (101/100) ρ, Tendsto (fun n => harmonic ρ π₀ (e (φ n)) x) atTop (𝓝 (P x)) := by
  let D := Icc (101/100:ℝ) ρ
  let X (n : ℕ) := boundedTime ρ π₀ hρ (e n)
  let A := X '' {n | Floor ρ a (e n) ∧ p n}
  let B := |π₀|+ρ/a
  have hc : IsCompact (closure A) := by
    apply arzela_ascoli (Icc (-B) B) isCompact_Icc
    · rintro _ x ⟨n,hn,rfl⟩
      exact abs_le.mp (harmonic_bound π₀ ha hn.1 x.property)
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε*a,by positivity,?_⟩
    rintro y hy ⟨_,n,hn,rfl⟩
    rw [Subtype.dist_eq,Real.dist_eq] at hy
    rw [Real.dist_eq]
    exact (harmonic_lip π₀ ha hn.1 x.property y.property).trans_lt
      (by field_simp; linarith only [hy])
  obtain ⟨φ,hφ,hp'⟩ := exists_seq_forall_of_frequently (hp.and_eventually h)
  have he (n : ℕ) : (X ∘ φ) n ∈ closure A :=
    subset_closure ⟨φ n,⟨(hp' n).2,(hp' n).1⟩,rfl⟩
  obtain ⟨P,_,ψ,hψ,hP⟩ := hc.tendsto_subseq he
  refine ⟨φ ∘ ψ,fun x => if hx : x ∈ D then P ⟨x,hx⟩ else 0,
    hφ.comp hψ.tendsto_atTop,fun n => (hp' (ψ n)).1,?_⟩
  intro x hx
  simp only [dite_eq_left (show x ∈ D from hx)]
  have heval : Continuous (fun F : D →ᵇ ℝ => F ⟨x,hx⟩) := by fun_prop
  exact heval.continuousAt.tendsto.comp hP

def times (ρ π₀ : ℝ) (e : ℕ → Exterior) (n : ℕ) := harmonic ρ π₀ (e n)

private theorem data {P : ℝ → ℝ} (ha : 0 < a) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (h : ∀ᶠ n in atTop, Floor ρ a (e n))
    (hP : ∀ x ∈ Icc (101/100) ρ, Tendsto (fun n => harmonic ρ π₀ (e n) x) atTop (𝓝 (P x))) :
    Outer t (startSeq ρ π₀ e t) (times ρ π₀ e) P ρ (|π₀|+ρ/a) :=
  ⟨Eventually.of_forall fun _ => ⟨rfl,harmonic_start _ hρ hπ⟩,
    Eventually.of_forall fun _ => harmonic_cont _ _ hρ,
    h.mono fun _ hn _ hx => harmonic_bound π₀ ha hn hx,hP⟩

theorem Fixed.outer (h : Fixed e t ρ) (hl : CoreLimit e t)
    (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀) {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ (φ : ℕ → ℕ) (P : ℝ → ℝ) (B : ℝ), Tendsto φ atTop atTop ∧
      (∀ n, p (φ n)) ∧ 1 ≤ B ∧
      Outer (t ∘ φ) (startSeq ρ π₀ e t ∘ φ) (times ρ π₀ e ∘ φ) P ρ B ∧
      Outer (t ∘ φ) (startSeq ρ π₀ (refs e) t ∘ φ) (times ρ π₀ (refs e) ∘ φ) P ρ B := by
  let a := floorValue/2
  have ha : 0 < a := half_pos floorValue_pos
  have hh := h.floors hl hρ
  obtain ⟨d,hd,h₀⟩ := h
  obtain ⟨φ,P,hφ,hp',hP⟩ := harmonic_compact ha hρ π₀ (hh.mono fun _ hn => hn.1) hp
  have hB : 1 ≤ |π₀|+ρ/a := by
    obtain ⟨n,hn⟩ := hh.exists
    have hx : (101/100:ℝ) ∈ Icc (101/100) ρ := ⟨le_rfl,by linarith⟩
    exact (harmonic_start (e n) hρ hπ).trans
      ((le_abs_self _).trans (harmonic_bound π₀ ha hn.1 hx))
  refine ⟨φ,P,_,hφ,hp',hB,
    data (e := e ∘ φ) ha hρ hπ (hφ.eventually (hh.mono fun _ hn => hn.1)) hP,
    data (e := refs e ∘ φ) ha hρ hπ (hφ.eventually (hh.mono fun _ hn => hn.2)) ?_⟩
  intro x hx
  have hz : Tendsto (fun n => harmonic ρ π₀ (e (φ n)) x -
      harmonic ρ π₀ (refs e (φ n)) x) atTop (𝓝 0) := by
    have hw := ((rate_zero hl hd).comp hφ).const_mul (ρ/a^2)
    rw [mul_zero] at hw
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_const_nhds.squeeze' hw (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [hφ.eventually hh,hφ.eventually h₀] with n hn hdn
    exact harmonic_diff π₀ ha hn.1 hn.2 hdn hx
  have hw := (hP _ hx).sub hz
  simp only [sub_sub_cancel, sub_zero] at hw
  exact hw

end HawkingRadiation.Density
