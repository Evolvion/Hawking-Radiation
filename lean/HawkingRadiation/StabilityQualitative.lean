import HawkingRadiation.PhysicalComparison

/-! # Uniform convergence to the smooth family at first-order equality

For the qualitative conclusion the two-cost limit suffices. No error
estimate at a higher order is used.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Stability Density HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ s ε : ℝ}

theorem CoreLimit.uniform_near (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hm : Tendsto (fun n => (e n).Mg ρ) atTop (𝓝 muStar)) (hs : Small s) :
    ∀ᶠ n in atTop, Near (e n) ρ s ∧ Near (reference (e n).τ) ρ s := by
  have ht := cold_scale c.cold c.scale
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  have hc : Tendsto (fun n => atCut (e n) ρ - cost Support.seriesMoment muStar AStar)
      atTop (𝓝 0) := by
    have hh := (hm.const_mul Support.seriesMoment).add
      ((tendsto_const_nhds (x := 12*π-2*Support.seriesMoment)).div c.fixed AStar_pos.ne')
    simpa only [sub_self,cost,atCut,Pi.div_apply] using hh.sub_const (cost Support.seriesMoment muStar AStar)
  have hp := hs.pos
  have hz := penalty_pos
  have hu : 1/2 < AStar := by unfold AStar; linarith [(core_bounds lStar_mem).1]
  filter_upwards [ht.eventually (reference_at_cut hρ),ht.eventually reference_temperature,
    c.moving.eventually_const_lt hu,ht'.eventually_lt_const (by positivity : 0 < s^8/10000),
    ht'.eventually_lt_const (by positivity : 0 < penalty*(s^8/10000)),
    hc.eventually_lt_const (by positivity : 0 < penalty*(s^8/10000))] with n hh hτ ha hl hb hd
  constructor
  · apply near_of_cost hs hρ hl.le _ hd.le
    have ht₀ := scale_pos c.scale n
    have hu : 1+t n ≤ 1+(e n).τ := by rw [c.scale]; nlinarith [pi_gt_three]
    exact ha.le.trans ((e n).lapse_mono (show 1 ≤ 1+t n by linarith)
      (show 1 ≤ 1+(e n).τ by linarith) hu)
  exact near_of_cost hs hρ (by rw [hτ]; exact hl.le) (by rw [hτ]; exact hh.1)
    (hh.2.trans hb.le)

theorem CoreLimit.uniform_fields (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hm : Tendsto (fun n => (e n).Mg ρ) atTop (𝓝 muStar)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (101/100) ρ,
      |(e n).g x-(reference (e n).τ).g x| < ε ∧
      |(e n).A x-(reference (e n).τ).A x| < ε ∧
      |(e n).M x-(reference (e n).τ).M x| < ε := by
  obtain ⟨s,hs,hh⟩ := (eventually_small.and (Ioo_mem_nhdsGT
    (by positivity : 0 < ε/104))).exists
  filter_upwards [c.uniform_near hρ hm hs] with n hn x hx
  obtain ⟨h₁,h₂,h₃⟩ := hn.1.speed hn.2 hx
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,hh.1,hh.2]

theorem Cold.uniform_fields (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
    (hρ : 60 ≤ ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (101/100) ρ,
      |(e n).g x-(reference (e n).τ).g x| < ε ∧
      |(e n).A x-(reference (e n).τ).A x| < ε ∧
      |(e n).M x-(reference (e n).τ).M x| < ε :=
  (h.rigidity he).1.uniform_fields hρ (h.fixed_mass he hρ) hε

theorem Competitor.floors (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    ∀ᶠ n in atTop, Floor ρ (floorValue/2) (e n) ∧
      Floor ρ (floorValue/2) (reference (e n).τ) := by
  filter_upwards [h.cold_sequence.uniform_fields h.optimal_slope hρ (half_pos floorValue_pos),
    h.cold.eventually (reference_floor hρ)] with n hn hf
  exact ⟨fun x hx => by linarith only [(abs_lt.mp (hn x hx).1).1,hf x hx],
    fun x hx => (half_le_self floorValue_pos.le).trans (hf x hx)⟩

end HawkingRadiation
