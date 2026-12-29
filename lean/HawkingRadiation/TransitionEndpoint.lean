import HawkingRadiation.TransitionThermal
import HawkingRadiation.TransitionScale

/-! # A test at the upper endpoint of the temperature interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

/-- The optical tangent extends to the Schwarzschild endpoint even
though the positive lapse variation there need not be admissible. -/
theorem schwarzschild_tangent (hr : 1 < r) (hs : 1 < s) :
    Direction.lapse.optical 1 r s =
      if r < s then 1
      else (s-1)*((1+4*(s-1))/(r-1)^2 - 2/(r-1)) := by
  have hp := zero_lt_one.trans hr
  have hx : 0 < 1-1/r := sub_pos.mpr ((div_lt_one hp).mpr hr)
  have hy : 0 < r-1 := sub_pos.mpr hr
  rw [Direction.optical,lapse_jump hr hs,Layer.RN,sub_self,zero_div,sub_zero,mul_one]
  split
  · rw [neg_neg,div_self (sq_pos_of_pos hx).ne']
  rw [show 1-1/r = (r-1)/r by field_simp]
  field_simp
  ring

theorem Direction.temp_cont (d : Direction) (hτ : τ ∈ Ioc (0:ℝ) 1) (hs : 1 < s) :
    ContinuousWithinAt (fun u => d.price u s) (Ioc (0:ℝ) 1) τ :=
  d.temp_cont_of_pairing hτ hs fun _ hr =>
    charged_pairing_cont hτ hr (fun _ hk => p_scale_cont hτ hk hr)
      (fun _ hk => q_scale_cont hτ hk hr)

theorem Direction.endpoint_negative (d : Direction) (hs : 1 < s) (hn : d.price 1 s < 0) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1, d.price τ s < 0 := by
  have ht := d.temp_cont (τ := 1) ⟨zero_lt_one,le_rfl⟩ hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (ht.tendsto.eventually_lt_const hn)
  have hc : max (1-δ) (1/2:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_max_of_lt_right (by norm_num),max_lt (by linarith) (by norm_num)⟩
  refine ⟨_,hc,?_⟩
  intro u hu
  refine hd ⟨Metric.mem_ball.mpr ?_,hc.1.trans hu.1,hu.2.le⟩
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hu.2)]
  linarith only [(max_lt_iff.mp hu.1).1]

/-- No final interval of spherical optimality can exist if the limiting
response is negative at a single radius. The upper endpoint is excluded. -/
theorem endpoint_descent (ha : 1 < a) (hab : a < b) (hs : s ∈ Icc a b)
    (hn : lapsePrice 1 s < 0) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1, ∀ η : ℝ, 0 < η →
      ∃ e : Exterior, Layer.Smooth e ∧ e.asymptotic ∧ Localized e a b ∧ e.τ = τ ∧
        0 < size e a b ∧ size e a b < η ∧ sphericalPower e < Charged.power τ := by
  obtain ⟨c,hc,h⟩ := Direction.lapse.endpoint_negative (ha.trans_le hs.1) hn
  refine ⟨c,hc,?_⟩
  intro u hu η hη
  have ht : u ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans hu.1,hu.2⟩
  obtain ⟨e,he,hf,hl,ht,hg,hs,hp⟩ := descent ha hab ht ⟨s,hs,.inl (h u hu)⟩ η hη
  exact ⟨e,he,⟨he.outside,hf⟩,hl,ht,hg,hs,hp⟩

theorem terminal_interval (hs : 1 < s) (hn : lapsePrice 1 s < 0) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1,
      classPower Exterior.asymptotic sphericalPower τ < Charged.power τ := by
  obtain ⟨c,hc,h⟩ := endpoint_descent hs (lt_add_one s) ⟨le_rfl,(lt_add_one s).le⟩ hn
  refine ⟨c,hc,?_⟩
  intro u hu
  obtain ⟨e,_,he,_,ht,_,_,hp⟩ := h u hu 1 zero_lt_one
  refine lt_of_le_of_lt (csInf_le ⟨0,?_⟩ ⟨e,he,ht,rfl⟩) hp
  rintro _ ⟨f,_,_,rfl⟩
  exact Angular.sphere_nonneg f

end HawkingRadiation.Response
