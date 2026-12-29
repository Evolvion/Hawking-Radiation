import HawkingRadiation.FreedomShellExterior
import HawkingRadiation.FreedomShellPower

/-! # Prescribing the asymptotic mass to arbitrary accuracy in total power -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

/-- A smooth layer carrying any prescribed additional mass, in the
normalization of `Exterior.M`. The horizon density is unchanged, and the
relative lapse and temperature decrements are at most ε. -/
theorem escape {e : Exterior} {m b ε : ℝ} (he : Layer.Smooth e)
    (hv : ∀ r, 7 ≤ r → e.M r = m ∧ e.A r = 1 ∧ e.E r = 0 ∧ e.P r = 0 ∧ e.S r = 0)
    (hb : 0 < b) (hε : 0 < ε) :
    ∃ (E : Exterior) (α : ℝ), Layer.Smooth E ∧ 0 < α ∧ 1-ε ≤ α ∧ α ≤ 1 ∧
      E.A 1 = α*e.A 1 ∧ E.E 1 = e.E 1 ∧ E.τ = α*e.τ ∧
      |Angular.power E-Angular.power e| ≤ ε ∧ Tendsto E.M atTop (𝓝 (m+b)) := by
  let R (n : ℕ) := max 8 (2*(m+b)) + (n:ℝ)
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hp (n : ℕ) : Shell.Parameters e m b (R n) := by
    have hu : max 8 (2*(m+b)) ≤ R n := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact ⟨hv,hb,lt_of_lt_of_le (by norm_num : (7:ℝ) < 8) ((le_max_left _ _).trans hu),
      (le_max_right _ _).trans hu⟩
  let E (n : ℕ) := Shell.attach (hp n)
  let α (n : ℕ) := Shell.lapse m b (R n) 1
  have ha : Tendsto α atTop (𝓝 1) := by
    have hd := ((tendsto_const_nhds (x := b)).div_atTop hR).const_sub 1
    rw [sub_zero] at hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds
      (fun n => (Shell.bounds (hp n)).1) (fun n => (Shell.bounds (hp n)).2)
  have hh : Escape e E R α := ⟨fun n => Shell.inside (hp n),hR,ha⟩
  have ht := hh.total.sub_const (Angular.power e)
  rw [sub_self] at ht
  obtain ⟨n,hn,hu⟩ := ((ha.eventually_const_lt (sub_lt_self 1 hε)).and
    (ht.abs.eventually_lt_const (by simpa only [abs_zero] using hε))).exists
  have hs := hh.inside n
  exact ⟨E n,α n,Shell.smooth (hp n) he,hs.positive,hn.le,hs.unit,rfl,
    Shell.density (hp n),hs.temp,hu.le,Shell.mass (hp n)⟩

end HawkingRadiation.Freedom
