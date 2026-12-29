import HawkingRadiation.NearHorizonBounds

/-! # The admissible exterior and exact core and tail parameters -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.NearHorizon

variable {ε r : ℝ}

theorem P_h (hε : 0 < ε) : P ε 1 = -q/2 := by
  simp only [P,Q,W,A_core hε R_gt.le,charge_left,one_pow,div_one]

def exterior (hε : 0 < ε) : Exterior where
  f := f ε
  A := A ε
  E := E ε
  P := P ε
  S := S ε
  cf := (smooth_fields ε).1.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cA := (smooth_A ε).continuous.continuousOn
  cP := (smooth_fields ε).2.2.1.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  horizon := by rw [f,H,K_one,zero_div,zero_div]
  regular := by rw [P,E,H,K_one,zero_div,zero_mul,add_zero]; ring
  nondegenerate := by rw [P_h hε]; norm_num [q]
  f_pos := fun hr => f_pos ε hr
  A_pos := fun _ => A_pos _ _
  normalized := tendsto_const_nhds.congr'
    ((eventually_ge_atTop (R+ε)).mono fun _ h => (A_tail hε h).symm)
  radial := fun hr => (dec hε hr).1
  tangential := fun hr => (dec hε hr).2
  df := fun hr => metric_deriv ε (zero_lt_one.trans hr)
  dA := fun hr => lapse_deriv ε (zero_lt_one.trans hr) (f_pos ε hr)
  dP := fun hr => pressure_deriv ε (zero_lt_one.trans hr) (f_pos ε hr)

theorem smooth (hε : 0 < ε) : Layer.Smooth (exterior hε) :=
  ⟨(smooth_fields ε).1,(smooth_A ε).contDiffOn,(smooth_fields ε).2⟩

theorem temperature (hε : 0 < ε) : (exterior hε).τ = τ := by
  change A ε 1 * (1+2*P ε 1) = τ
  rw [P_h hε,A_core hε R_gt.le]
  norm_num [a,q,τ]

theorem core (hε : 0 < ε) (hr : r ∈ Icc (1:ℝ) R) :
    (exterior hε).f r = (1-1/r)*(1-q/r) ∧ (exterior hε).A r = a ∧
    (exterior hε).Q r = q/r^2 := by
  have hp := zero_lt_one.trans_le hr.1
  refine ⟨?_,A_core hε hr.2,?_⟩
  · change f ε r = _
    rw [f,H,K_core hε hr,A_core hε hr.2]
    have := a_pos
    field_simp
  · change -2*P ε r = _
    rw [P,Q,W,A_core hε hr.2,charge_left]
    ring

def mass (ε : ℝ) := R+ε + ν/(R+ε) - K ε (R+ε)
def tailSpeed (m r : ℝ) := 1 - m/r + ν/r^2
def coreSpeed (r : ℝ) := a*((1-1/r)*(1-q/r))

theorem K_tail (hε : 0 < ε) (hr : R+ε ≤ r) :
    K ε r = r + ν/r - mass ε := by
  let G (x : ℝ) := x+ν/x
  have h₀ : 0 < R+ε := add_pos R_pos hε
  have hi : IntervalIntegrable (source ε) volume (R+ε) r :=
    ((smooth_source ε).continuousOn.mono
      (show uIcc (R+ε) r ⊆ Ioi 0 by
        rw [uIcc_of_le hr]
        intro x hx
        exact h₀.trans_le hx.1)).intervalIntegrable
  have hd : ∀ x ∈ uIcc (R+ε) r, HasDerivAt G (source ε x) x := by
    rw [uIcc_of_le hr]
    intro x hx
    have hp := h₀.trans_le hx.1
    refine ((hasDerivAt_id' x).fun_add
      ((hasDerivAt_const _ ν).fun_div (hasDerivAt_id' x) hp.ne')).congr_deriv ?_
    rw [source,W,A_tail hε hx.1,charge_right]
    field_simp
    ring
  have hk : ∀ x ∈ uIcc (R+ε) r, HasDerivAt (K ε) (source ε x) x := by
    rw [uIcc_of_le hr]
    exact fun x hx => dK ε (h₀.trans_le hx.1)
  have he := (intervalIntegral.integral_eq_sub_of_hasDerivAt hk hi).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi)
  dsimp only [G] at he
  unfold mass
  linarith only [he]

theorem tail (hε : 0 < ε) (hr : R+ε ≤ r) :
    (exterior hε).f r = tailSpeed (mass ε) r ∧ (exterior hε).A r = 1 ∧
    (exterior hε).Q r = ν/r^2 := by
  have hp := (add_pos R_pos hε).trans_le hr
  refine ⟨?_,A_tail hε hr,?_⟩
  · change f ε r = _
    rw [f,H,K_tail hε hr,A_tail hε hr,tailSpeed]
    field_simp
    ring
  · change -2*P ε r = _
    rw [P,Q,W,A_tail hε hr,charge_right]
    ring

theorem mass_limit : Tendsto mass (𝓝[>] 0) (𝓝 μ) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hj : Tendsto (fun ε => R+ε) (𝓝[>] (0:ℝ)) (𝓝 R) :=
    by simpa only [add_zero] using ht.const_add R
  have hk : Tendsto (fun ε => K ε (R+ε)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have hh := ht.const_add C
    rw [add_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with ε h
    · have hε : 0 < ε := h
      have hlo := (K_bounds ε R_gt.le (le_add_of_nonneg_right hε.le)).1
      rw [K_at_R hε] at hlo
      linarith only [hlo,hε]
    · have hε : 0 < ε := h
      have hhi := (K_bounds ε R_gt.le (le_add_of_nonneg_right hε.le)).2
      rw [K_at_R hε] at hhi
      linarith only [hhi]
  exact (hj.add (tendsto_const_nhds.div hj R_pos.ne')).sub hk

theorem metric_lower (hε : 0 < ε) (hr : 1 < r) :
    7/10*(r-1)/r ≤ (exterior hε).g r := by
  have hp := zero_lt_one.trans hr
  have hh := (K_bounds ε le_rfl hr.le).1
  rw [K_one,sub_zero] at hh
  change _ ≤ A ε r * f ε r
  rw [f,H,← mul_div_assoc,show A ε r * (K ε r/(A ε r)^2) = K ε r/A ε r by
    have := A_pos ε r
    field_simp]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (A_pos ε r)).mpr
    ((mul_le_of_le_one_right (by linarith : 0 ≤ 7/10*(r-1))
      (A_range ε r).2).trans hh)) hp.le

end HawkingRadiation.NearHorizon
