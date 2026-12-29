import HawkingRadiation.FreedomCoreJoin

/-! # The assembled two-layer exterior -/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom
open HawkingRadiation.Freedom.Inner
variable {δ γ ε R r : ℝ}

namespace Fit

variable (h : Fit δ γ ε R)

theorem one_le (h : Fit δ γ ε R) : 1 ≤ join δ := (join_bounds h.range).1.le

theorem beyond (h : Fit δ γ ε R) (hr : join δ < r) : 1 < r/R :=
  (one_lt_div h.pos_radius).mpr (h.before.trans hr)

def exterior : Exterior where
  f := stitch δ R (f δ γ ε) h.base.f
  A := stitch δ R (innerA δ γ) h.base.A
  E := stitch δ R (E δ γ ε) h.base.E
  P := stitch δ R (P δ γ ε) h.base.P
  S := stitch δ R (S δ γ ε) h.base.S
  cf := h.smooth_fields.1.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cA := h.smooth_fields.2.1.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cP := h.smooth_fields.2.2.2.1.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  horizon := by rw [left _ _ _ h.one_le,f,F_left,zero_div]
  regular := by rw [left _ _ _ h.one_le,left _ _ _ h.one_le,E,P,f,F_left]; ring
  nondegenerate := by
    rw [left _ _ _ h.one_le,P,Q,Z_left]
    have hp := div_pos h.pos (h.A_pos 1)
    linarith
  f_pos := by
    intro r hr
    rcases le_or_gt r (join δ) with hi|hi
    · rw [left _ _ _ hi]
      exact h.f_pos hr
    · rw [stitch,ite_eq_left hi]
      exact h.base.f_pos (h.beyond hi)
  A_pos := by
    intro r _
    rcases le_or_gt r (join δ) with hi|hi
    · rw [left _ _ _ hi]
      exact mul_pos (coreA_pos _) (h.A_pos _)
    · rw [stitch,ite_eq_left hi]
      exact h.base.A_pos (h.beyond hi).le
  normalized := by
    refine (h.base.normalized.comp (tendsto_id.atTop_div_const h.pos_radius)).congr' ?_
    filter_upwards [eventually_gt_atTop (join δ)] with r hr
    exact (ite_eq_left hr).symm
  radial := by
    intro r hr
    rcases le_or_gt r (join δ) with hi|hi
    · simp only [left _ _ _ hi]
      exact (h.dec hr).1
    · simp only [stitch,ite_eq_left hi]
      exact h.base.radial (h.beyond hi).le
  tangential := by
    intro r hr
    rcases le_or_gt r (join δ) with hi|hi
    · simp only [left _ _ _ hi]
      exact (h.dec hr).2
    · simp only [stitch,ite_eq_left hi]
      exact h.base.tangential (h.beyond hi).le
  df := by
    intro r hr
    rcases le_or_gt r (join δ) with hi|hi
    · simp only [left _ _ _ hi]
      exact (h.metric_deriv hr).congr_of_eventuallyEq (h.agree.1.nearLeft h.range hi)
    · rw [h.agree.1.right h.range hi.le,h.agree.2.2.1.right h.range hi.le]
      exact derivRight _ h.pos_radius hi (h.base.df (h.beyond hi))
  dA := by
    intro r hr
    rcases le_or_gt r (join δ) with hi|hi
    · simp only [left _ _ _ hi]
      exact (h.lapse_deriv hr (coreA δ)).congr_of_eventuallyEq (h.agree.2.1.nearLeft h.range hi)
    · rw [h.agree.2.1.right h.range hi.le,h.agree.2.2.1.right h.range hi.le,
        h.agree.2.2.2.1.right h.range hi.le,h.agree.1.right h.range hi.le]
      exact derivRight _ h.pos_radius hi (h.base.dA (h.beyond hi))
  dP := by
    intro r hr
    rcases le_or_gt r (join δ) with hi|hi
    · simp only [left _ _ _ hi]
      exact (h.pressure_deriv hr).congr_of_eventuallyEq (h.agree.2.2.2.1.nearLeft h.range hi)
    · rw [h.agree.2.2.2.2.right h.range hi.le,h.agree.2.2.1.right h.range hi.le,
        h.agree.2.2.2.1.right h.range hi.le,h.agree.1.right h.range hi.le]
      exact derivRight _ h.pos_radius hi (h.base.dP (h.beyond hi))

theorem exterior_smooth : Layer.Smooth h.exterior := h.smooth_fields

theorem horizon :
    h.exterior.A 1 = γ * coreA δ ∧ h.exterior.E 1 = (1-ε/γ)/2 ∧
    h.exterior.τ = ε * coreA δ := by
  have hp := h.pos.trans_le h.temp_bounds.2.1
  simp only [Exterior.τ,exterior,left _ _ _ h.one_le,innerA,A_left,E,Q,Z_left,f,F_left,
    zero_div,zero_mul,add_zero,P]
  refine ⟨mul_comm _ _,trivial,?_⟩
  field_simp
  ring

theorem outside (hr : join δ ≤ r) :
    h.exterior.f r = h.base.f (r/R) ∧ h.exterior.A r = h.base.A (r/R) ∧
    h.exterior.E r = h.base.E (r/R) ∧ h.exterior.P r = h.base.P (r/R) ∧
    h.exterior.S r = h.base.S (r/R) :=
  ⟨h.agree.1.right h.range hr,h.agree.2.1.right h.range hr,h.agree.2.2.1.right h.range hr,
    h.agree.2.2.2.1.right h.range hr,h.agree.2.2.2.2.right h.range hr⟩

theorem centrifugal (hr : r ∈ Ioc 1 (join δ)) :
    ∃ d, HasDerivAt (Angular.centrifugal h.exterior) d r ∧ 0 ≤ d := by
  obtain ⟨d,hd,h₀⟩ := h.increasing hr (coreA δ)
  refine ⟨d,hd.congr_of_eventuallyEq ?_,h₀⟩
  filter_upwards [h.agree.1.nearLeft h.range hr.2,h.agree.2.1.nearLeft h.range hr.2]
    with s hs ha
  change h.exterior.f s = _ at hs
  change h.exterior.A s = _ at ha
  rw [Angular.centrifugal,Exterior.g,hs,ha,innerA,f]
  have hp := h.A_pos s
  field_simp

theorem vacuum (hr : 7 ≤ r) :
    h.exterior.M r = R*Layer.B lStar δ 1 ∧ h.exterior.A r = 1 ∧
    h.exterior.E r = 0 ∧ h.exterior.P r = 0 ∧ h.exterior.S r = 0 := by
  have hr' : 6 ≤ r/R := (le_div_iff₀ h.pos_radius).mpr (by linarith [h.bounds.2])
  obtain ⟨hf,ha,hq,hu⟩ := Layer.vacuum_region lStar_mem h.valid hr'
  obtain ⟨hf',ha',he',hp',hs'⟩ := h.outside (r := r) (by linarith [(join_bounds h.range).2])
  rw [Exterior.M,hf',ha',he',hp',hs']
  have he : Layer.Er lStar δ (r/R) = 0 := by simp [Layer.Er,Layer.density,hq,hu]
  refine ⟨?_,ha,he,?_,he⟩
  · have hr₀ : 0 < r := by linarith
    change r*(1-Layer.Fr lStar δ (r/R)) = _
    rw [hf]
    field_simp
    ring
  · change -Layer.Qr lStar δ (r/R)/2 = _
    rw [hq]; norm_num

theorem matching {u : ℝ} (hu : 0 < u) (ht : (reference u).τ = u)
    (hd : Layer.parameter lStar_mem u = δ) :
    Match h.exterior u R (join δ) := by
  refine ⟨h.exterior_smooth,ht,hu,h.bounds,join_bounds h.range,h.before,?_,
    fun _ hr => h.centrifugal hr⟩
  rw [show reference u = h.base by
    rw [reference,Function.comp_apply,hd,Layer.family_eq lStar_mem h.valid]; rfl]
  exact fun _ hr => h.outside hr

theorem error_temp : |h.exterior.τ - δ * coreA δ| ≤ 32*δ^3 := by
  have ha : coreA δ ≤ 1 := by
    have hh : h.base.A 1 = coreA δ :=
      (Layer.core_region lStar_mem h.valid zero_lt_one (by norm_num)).2.1
    rw [← hh]
    exact h.base.lapse_le_one le_rfl
  rw [h.horizon.2.2,← sub_mul,abs_mul,abs_of_pos (coreA_pos δ)]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans
    (abs_le.mpr ⟨by linarith [h.temp.1,pow_pos h.range.1 3],by linarith [h.temp.2]⟩)

end Fit

end HawkingRadiation.Freedom
