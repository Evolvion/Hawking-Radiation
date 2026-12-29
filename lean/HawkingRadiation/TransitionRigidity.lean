import HawkingRadiation.TransitionOptimality

/-! # Rigidity at the maximal allowed temperature -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

/-- Equality in the area-temperature inequality fixes the lapse everywhere. -/
theorem maximal_lapse (h : e.τ = 1) (hr : 1 ≤ r) : e.A r = 1 := by
  have hp : e.P 1 ≤ 0 := by rw [e.regular]; exact neg_nonpos.mpr (e.E_nonneg le_rfl)
  have he : 1 ≤ e.A 1 := by
    calc
      1 = e.A 1 * (1+2*e.P 1) := h.symm
      _ ≤ e.A 1 := mul_le_of_le_one_right (e.A_pos le_rfl).le (by linarith)
  exact le_antisymm (e.lapse_le_one hr) (he.trans (e.lapse_mono (mem_Ici.mpr le_rfl) hr hr))

theorem maximal_radial (h : e.τ = 1) (hr : 1 < r) : e.E r + e.P r = 0 := by
  have hd : HasDerivAt e.A 0 r := by
    refine (hasDerivAt_const r (1:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with x hx using maximal_lapse h (le_of_lt hx)
  have hu := (e.dA hr).unique hd
  rw [maximal_lapse h hr.le,one_mul] at hu
  exact (div_eq_zero_iff.mp ((div_eq_zero_iff.mp hu).resolve_right (zero_lt_one.trans hr).ne')).resolve_right
    (e.f_pos hr).ne'

/-- The tangential energy bound makes P/r² nondecreasing. -/
theorem maximal_vacuum (h : e.τ = 1) (hr : 1 < r) :
    e.P r = 0 ∧ e.E r = 0 ∧ e.S r = 0 := by
  have hh : e.P 1 = 0 := by
    have hu := h
    rw [Exterior.τ,maximal_lapse h le_rfl,one_mul] at hu
    linarith
  have hm : MonotoneOn (fun x => e.P x / x^2) (Ici 1) := by
    refine monotone_from_horizon (e.cP.div (continuousOn_id.pow 2)
      (fun x hx => (sq_pos_of_pos (zero_lt_one.trans_le hx)).ne')) ?_
    intro x hx
    have hp := zero_lt_one.trans hx
    have hd := (e.dP hx).div ((hasDerivAt_id' x).pow 2) (sq_pos_of_pos hp).ne'
    rw [maximal_radial h hx,zero_div,zero_mul,zero_div,sub_zero] at hd
    refine ⟨_,hd,div_nonneg ?_ (sq_nonneg _)⟩
    have hv : e.P x ≤ e.S x := by
      linarith [(abs_le.mp (e.tangential hx.le)).1,maximal_radial h hx]
    norm_num [Pi.pow_apply]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg x)]
  have he := hm (mem_Ici.mpr le_rfl) hr.le hr.le
  simp only [hh,zero_div] at he
  rw [le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hr)),zero_mul] at he
  have hz : e.E r = 0 := by linarith [maximal_radial h hr,e.E_nonneg hr.le]
  have hs := e.tangential hr.le
  rw [hz] at hs
  exact ⟨by linarith [maximal_radial h hr],hz,abs_nonpos_iff.mp hs⟩

theorem maximal_metric (h : e.τ = 1) (hr : 1 ≤ r) :
    e.A r = 1 ∧ e.f r = 1-1/r := by
  have hm : MonotoneOn (fun x => -e.M x) (Ici 1) := by
    refine monotone_from_horizon ((continuousOn_id.mul (continuousOn_const.sub e.cf)).neg) ?_
    intro x hx
    exact ⟨_,(e.dM hx).neg,by rw [(maximal_vacuum h hx).2.1]; norm_num⟩
  have hv := neg_le_neg_iff.mp (hm (mem_Ici.mpr le_rfl) hr hr)
  have he := le_antisymm hv (e.mass_mono (mem_Ici.mpr le_rfl) hr hr)
  rw [Exterior.M,Exterior.M,e.horizon,sub_zero,one_mul] at he
  refine ⟨maximal_lapse h hr,?_⟩
  have := zero_lt_one.trans_le hr
  field_simp
  linarith

theorem maximal_power (h : e.τ = 1) : sphericalPower e = Charged.power 1 := by
  have hc : (Charged.exterior 1).τ = 1 := Charged.temperature ⟨zero_lt_one,le_rfl⟩
  have he (x : ℝ) (hx : 1 < x) : 1/e.g x - 1/(Charged.exterior 1).g x = 0 := by
    obtain ⟨ha,hf⟩ := maximal_metric h hx.le
    obtain ⟨hu,hv⟩ := maximal_metric hc hx.le
    rw [Exterior.g,Exterior.g,ha,hf,hu,hv,sub_self]
  have hw := power_difference (h.trans hc.symm) (le_refl (0:ℝ))
    (fun x hx => by rw [he x hx,abs_zero,zero_div])
  apply sub_eq_zero.mp
  refine hw.trans ?_
  refine Eq.trans (b := ∫ _ : ℝ in Ioi 1, (0:ℝ)) ?_ (by simp)
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [he x hx,zero_mul])

theorem maximal_infimum : classPower Exterior.asymptotic sphericalPower 1 = Charged.power 1 := by
  have ht := Charged.temperature (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)
  have he : (Charged.exterior 1).asymptotic := by
    refine ⟨(Charged.smooth ⟨zero_lt_one,le_rfl⟩).outside,1,?_⟩
    refine (tendsto_const_nhds (x := (1:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have := zero_lt_one.trans hx
    rw [Exterior.M,(maximal_metric ht hx.le).2]
    field_simp
    ring
  apply le_antisymm
  · refine csInf_le ⟨0,?_⟩ ⟨_,he,ht,rfl⟩
    rintro _ ⟨f,_,_,rfl⟩
    exact Angular.sphere_nonneg f
  · refine le_csInf ⟨_,_,he,ht,rfl⟩ ?_
    rintro _ ⟨f,_,hf,rfl⟩
    exact (maximal_power hf).ge

end HawkingRadiation.Response
