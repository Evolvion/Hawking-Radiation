import HawkingRadiation.ReferenceWaveOffset

/-! # The finite limit of the physical time shift -/
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open HawkingRadiation.Uniform

namespace Offset
open Layer Support

variable {l d t α μ : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100))

theorem left_eq (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    (∫ x in (2:ℝ)..Layer.rad l d 0, travel (exterior hl hd).g x) =
    ∫ x in (2:ℝ)..Layer.rad l d 0, left l d x := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith [left_boundary hl hd] : 2 ≤ Layer.rad l d 0)]
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  have hu : back l d x ≤ 0 := (rad_strictMono hl hd).le_iff_le.mp
    ((rad_back hl hd x).trans_le hx.2)
  change 1/((Ar l d x*Fr l d x)*x^2) = left l d x
  simp only [Ar,Fr,Br,qr,metricF,pressureQ,Function.comp_apply,id_eq,left,
    charge_eq (Ioc_subset_Icc_self hd),max_eq_left hx.1,(A_ends hl d).1 _ hu,
    (B_ends hl d).1 _ hu,q_left d hu,ci]
  have hp : 0 < 2-d := by linarith [hd.2]
  field_simp
  ring

theorem right_eq (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    lead (exterior hl hd).g (Layer.rad l d 1) = -log (1-1/X l 0)/B l d 1 := by
  let m := B l d 1
  let a := Layer.rad l d 1
  let F (x : ℝ) := log (1-m/x)/m
  have hm : 0 < m := B_pos _ _ (by linarith [hd.2])
  have hx : 2 < X l 0 := by
    have hu := aux_gt hl 0 1
    rwa [aux_zero,q_right 0 le_rfl] at hu
  have he : a = X l 0 * m := by
    simp only [a,m,Layer.rad,shape,stationary_profile,q_right d le_rfl,sub_self,mul_zero,add_zero]
  have ha : m < a := by rw [he]; exact lt_mul_of_one_lt_left hm (by linarith)
  have he' (x : ℝ) (h : x ∈ Ici a) :
      travel (exterior hl hd).g x = 1/((1-m/x)*x^2) := by
    have hv : 1 ≤ back l d x := (rad_strictMono hl hd).le_iff_le.mp
      ((le_of_eq (rad_back hl hd x).symm).trans' h)
    change 1/((Ar l d x*Fr l d x)*x^2) = _
    simp only [Ar,Fr,Br,qr,metricF,pressureQ,Function.comp_apply,id_eq,(A_ends hl d).2 _ hv,
      (B_ends hl d).2 _ hv,q_right d hv,zero_mul,zero_div,add_zero,one_mul,m]
  have hd' (x : ℝ) (h : x ∈ Ici a) :
      HasDerivAt F (travel (exterior hl hd).g x) x := by
    have h₀ := ha.trans_le h
    have h₁ := hm.trans h₀
    have hp : 0 < 1-m/x := sub_pos.mpr ((div_lt_one h₁).mpr h₀)
    rw [he' x h]
    apply (((((hasDerivAt_const x m).fun_div (hasDerivAt_id' x) h₁.ne').const_sub 1).log
      hp.ne').div_const m).congr_deriv
    field_simp
    ring
  have hp (x : ℝ) (h : x ∈ Ioi a) : 0 ≤ travel (exterior hl hd).g x := by
    rw [he' x (Ioi_subset_Ici_self h)]
    have h₀ := ha.trans h
    have h₁ := hm.trans h₀
    have hu : 0 < 1-m/x := sub_pos.mpr ((div_lt_one h₁).mpr h₀)
    positivity
  have hf : Tendsto F atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := m)).div_atTop
      (tendsto_id (α := ℝ))).const_sub 1
    rw [sub_zero] at hh
    simpa only [log_one,zero_div] using! (hh.log one_ne_zero).div_const m
  rw [lead,integral_Ioi_of_hasDerivAt_of_nonneg' hd' hp hf,zero_sub]
  change -F a = -log (1-1/X l 0)/m
  unfold F
  rw [he,show m/(X l 0*m) = 1/X l 0 by field_simp,neg_div]

theorem exact (hd : d ∈ Ioc (0:ℝ) (1/4)) {d' : ℝ}
    (h : Profile (exterior hl hd) t α d' μ) :
    lead (exterior hl hd).g 2 = total l d := by
  let a := Layer.rad l d 0
  let b := Layer.rad l d 1
  have ha : 2 ≤ a := by unfold a; linarith [left_boundary hl hd]
  have hb : a ≤ b := (rad_strictMono hl hd).monotone zero_le_one
  have hu := intervalIntegral.integral_Ioi_sub_Ioi
    (h.travel_bound (r := 2) le_rfl).1 ha
  have hv := intervalIntegral.integral_Ioi_sub_Ioi (h.travel_bound ha).1 hb
  rw [left_eq hl hd] at hu
  rw [middle_eq hl hd] at hv
  have hw := right_eq hl hd
  unfold lead at hw ⊢
  unfold total
  dsimp only [a,b] at hu hv
  rw [neg_div] at hw
  rw [← hu,← hv,hw]
  ring

end Offset

def bStar := Offset.total lStar 0 - 1/AStar

theorem lead_limit :
    Tendsto (fun τ => lead (reference τ).g 2) (𝓝[>] (0:ℝ)) (𝓝 (Offset.total lStar 0)) := by
  have hh := (Offset.total_cont lStar_mem).tendsto.comp
    (tendsto_nhdsWithin_iff.mp (Layer.parameter_tendsto lStar_mem)).1
  apply hh.congr'
  filter_upwards [Layer.parameter_spec lStar_mem,reference_eventually] with τ hd hu
  obtain ⟨_,d,h⟩ := hu
  have he : reference τ = Layer.exterior lStar_mem hd.1 := Layer.family_eq lStar_mem hd.1
  rw [he] at h ⊢
  exact (Offset.exact lStar_mem hd.1 h).symm

theorem shift_limit {δ : ℝ → ℝ}
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Profile (reference τ) (horizonScale (reference τ))
      (AStar/2) (δ τ) ((reference τ).Mg 6)) :
    Tendsto (fun τ => shift (reference τ) (horizonScale (reference τ)) (δ τ))
      (𝓝[>] (0:ℝ)) (𝓝 bStar) := by
  have ha := reference_limits.1
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto δ (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    have hh := ht.div ha AStar_pos.ne'
    rw [zero_div] at hh
    refine tendsto_nhdsWithin_iff.mpr ⟨hh.congr' ?_,h.mono fun _ hx => hx.charge.1⟩
    filter_upwards [h,reference_temperature] with τ hx he
    exact (div_eq_iff ((reference τ).A_pos le_rfl).ne').mpr (he.symm.trans hx.temperature)
  have hl := ((hasDerivAt_log one_ne_zero).tendsto_slope_zero_right.comp hd)
  rw [inv_one] at hl
  have hh := lead_limit.sub (hl.div ha AStar_pos.ne')
  apply hh.congr'
  filter_upwards [h] with τ hx
  have hp := hx.time
  have hu := hx.charge.1
  have hv := (reference τ).A_pos (r := 1) le_rfl
  simp only [Function.comp_apply,smul_eq_mul,log_one,sub_zero,Pi.div_apply,shift,start]
  congr 1
  field_simp
  linear_combination -log (1+δ τ)*hx.charge_eq

end HawkingRadiation.ReferenceWave
