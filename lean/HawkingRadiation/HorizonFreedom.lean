import HawkingRadiation.FreedomDiagonal

/-! # Exactly which horizon and ADM limits can coexist at the optimal slope -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

/-- The ADM observable uses twice the mass in units of the horizon radius.
Every member has a finite limiting mass, including in the case where
these finite masses tend to infinity along the sequence. -/
def attainable (a d : ℝ) (l : Filter ℝ) :=
  ∃ (e : ℕ → Exterior) (m : ℕ → ℝ), Freedom.Attains e m a d ∧ Tendsto m atTop l

variable {a d M : ℝ}

theorem finite_horizon_freedom :
    attainable a d (𝓝 M) ↔ (a,d) ∈ horizonPairs ∧ muStar ≤ M := by
  constructor
  · rintro ⟨e,m,h,hm⟩
    exact ⟨h.cold.horizon_limits h.power h.lapse h.density,
      (h.cold.adm_lower h.power h.mass).limit_le hm⟩
  rintro ⟨h,hM⟩
  let B (n : ℕ) := (M-muStar)+1/((n:ℝ)+1)
  have ht : Tendsto B atTop (𝓝 (M-muStar)) := by
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
      (M-muStar)
  obtain ⟨e,m,hm,he⟩ := Freedom.independent h (B:=B)
    (fun n => add_pos_of_nonneg_of_pos (sub_nonneg.mpr hM) (by positivity))
  exact ⟨e,_,he,by simpa only [add_sub_cancel] using hm.add ht⟩

theorem divergent_horizon_freedom :
    attainable a d atTop ↔ (a,d) ∈ horizonPairs := by
  constructor
  · rintro ⟨e,m,h,_⟩
    exact h.cold.horizon_limits h.power h.lapse h.density
  intro h
  obtain ⟨e,m,hm,he⟩ := Freedom.independent h (B:=fun n => (n:ℝ)+1) (fun _ => by positivity)
  refine ⟨e,_,he,tendsto_atTop.2 ?_⟩
  intro x
  filter_upwards [hm.eventually_const_lt muStar_pos,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)] with n hn hn'
  linarith

end HawkingRadiation
