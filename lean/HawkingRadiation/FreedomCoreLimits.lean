import HawkingRadiation.FreedomCoreExterior

/-! # Choosing the horizon data and matching parameters -/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

variable {a d δ γ ε R u : ℝ}

/-- The lapse ratio controls the limiting horizon lapse, while the
temperature divided by the lapse controls the limiting density. -/
theorem choose_lapse (h : (a,d) ∈ horizonPairs) :
    ∃ (g : ℝ → ℝ) (G : ℝ), G*AStar = a ∧
      Tendsto g (𝓝[>] 0) (𝓝 G) ∧ Tendsto (fun x => x/g x) (𝓝[>] 0) (𝓝 (1-2*d)) ∧
      ∀ᶠ x in 𝓝[>] (0:ℝ), g x ∈ Icc (x+32*x^3) 1 := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun x : ℝ => x+32*x^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.add ((ht.pow 3).const_mul 32)
  have ha := AStar_pos
  change (a ∈ Ioc 0 AStar ∧ d = 1/2) ∨ (a = 0 ∧ d ∈ Icc 0 (1/2)) at h
  rcases h with ⟨hh,rfl⟩|⟨rfl,hh⟩
  · have hp := div_pos hh.1 ha
    refine ⟨fun _ => a/AStar,a/AStar,div_mul_cancel₀ _ ha.ne',tendsto_const_nhds,?_,?_⟩
    · simpa using ht.div_const (a/AStar)
    · filter_upwards [hu.eventually_lt_const hp] with x hx
      exact ⟨hx.le,(div_le_one ha).mpr hh.2⟩
  rcases hh.2.eq_or_lt with rfl|hd
  · have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht.sqrt
    refine ⟨Real.sqrt,0,zero_mul _,hs,?_,?_⟩
    · have he : 1-2*((1:ℝ)/2) = 0 := by norm_num
      rw [he]
      apply hs.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hp := mem_Ioi.mp hx
      rw [eq_div_iff (sqrt_pos_of_pos hp).ne',← sq,sq_sqrt hp.le]
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100)] with x hx
      have hp := hx.1
      refine ⟨le_trans (show x+32*x^3 ≤ 2*x by linarith [cube_small hx]) ?_,?_⟩
      · exact le_sqrt_of_sq_le (by linarith [mul_le_mul_of_nonneg_right hx.2 hp.le])
      · exact sqrt_le_iff.mpr ⟨zero_le_one,by linarith [hx.2]⟩
  have hp : 0 < 1-2*d := by linarith
  have hd' : 1-2*d ≤ 1 := by linarith [hh.1]
  have hg : Tendsto (fun x => (x+32*x^3)/(1-2*d)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using hu.div_const (1-2*d)
  refine ⟨_,0,zero_mul _,hg,?_,?_⟩
  · have ht' : Tendsto (fun x : ℝ => (1-2*d)/(1+32*x^2)) (𝓝[>] 0) (𝓝 (1-2*d)) := by
      simpa using! (tendsto_const_nhds (x := 1-2*d)).div
        (((ht.pow 2).const_mul 32).const_add 1) (by norm_num)
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hr := mem_Ioi.mp hx
    field_simp
  · filter_upwards [hg.eventually_lt_const zero_lt_one,self_mem_nhdsWithin] with x hx hx'
    have hr := mem_Ioi.mp hx'
    exact ⟨le_div_self (by positivity) hp hd',hx.le⟩

theorem coreA_limit : Tendsto coreA (𝓝[>] 0) (𝓝 AStar) := by
  have hh := (Layer.continuous_A lStar_mem 0).tendsto 0
  rw [Layer.A_zero lStar_mem] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem mass_limit : Tendsto (fun x => Layer.B lStar x 1) (𝓝[>] (0:ℝ)) (𝓝 muStar) := by
  have hh := (Layer.continuous_B lStar_mem 1).tendsto 0
  rw [Layer.B_zero lStar_mem] at hh
  exact hh.mono_left nhdsWithin_le_nhds

theorem ratio_error (h : LayerData δ γ ε) : |ε/γ-δ/γ| ≤ 32*δ^2 := by
  have hd := h.range.1
  have hp := h.pos.trans_le h.temp_bounds.2.1
  have hh : δ ≤ γ := by linarith [h.lapse.1,pow_pos hd 3]
  rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (show |ε-δ| ≤ 32*δ^3 from abs_le.mpr
    ⟨by linarith [h.temp.1,pow_pos hd 3],by linarith [h.temp.2]⟩).trans
      (by linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg δ)])

theorem error (h : Fit δ γ ε R) (hu : δ * coreA δ = u) (ha : AStar/2 ≤ coreA δ) :
    |R-1| + |join δ-1| + |h.exterior.τ-u| ≤ (103/(AStar/2)^3)*u^3 := by
  have hp := half_pos AStar_pos
  have hh : δ^3*(AStar/2)^3 ≤ u^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg h.range.1.le hp.le)
      ((mul_le_mul_of_nonneg_left ha h.range.1.le).trans_eq hu) _
  have he := h.error_temp
  rw [hu] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp _)]
  linarith only [hh,mul_le_mul_of_nonneg_right (add_le_add h.error he) (pow_nonneg hp.le 3)]

end HawkingRadiation.Freedom
