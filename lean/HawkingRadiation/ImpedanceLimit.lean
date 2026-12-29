import HawkingRadiation.ImpedanceWall

/-! No spectral mass is lost in removing the constant-radius lead.
At zero, test the same Poisson bound at the cutoff frequency. Above the
cutoff, the uniform scattering estimate gives dominated convergence. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {a b k t σ ε r : ℝ} {g N φ : ℝ → ℝ}

lemma cutoff_error {f : ℝ → ℝ} (ha : 0 < a) (hs : 0 < σ) (hε : 0 < ε)
    (hp : ∀ k, 0 < k → 0 ≤ f k)
    (hf : ∀ s, 0 < s → IntegrableOn (fun k => f k/(k^2+s^2)) (Ioi 0) ∧
      (∫ k in Ioi 0, f k/(k^2+s^2)) ≤ π/(2*s*a^2)) :
    dist (∫ k in Ioi 0, f k/(k^2+σ^2)) (∫ k in Ioi ε, f k/(k^2+σ^2)) ≤
      π*ε/(σ^2*a^2) := by
  let c := 2*ε^2/σ^2
  have hc : 0 ≤ c := by unfold c; positivity
  have hi := (hf σ hs).1.mono_set (Ioc_subset_Ioi_self : Ioc 0 ε ⊆ Ioi 0)
  have hj := (hf σ hs).1.mono_set (Ioi_subset_Ioi hε.le)
  have hu : IntegrableOn (fun x => c*(f x/(x^2+ε^2))) (Ioi 0) := (hf ε hε).1.const_mul c
  rw [Real.dist_eq,← Ioc_union_Ioi_eq_Ioi hε.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hj,add_sub_cancel_right,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun k hk =>
      div_nonneg (hp k hk.1) (by positivity))]
  refine (setIntegral_mono_on hi (hu.mono_set Ioc_subset_Ioi_self)
    measurableSet_Ioc ?_).trans ?_
  · intro k hk
    have hk' : 0 < k := hk.1
    have he := pow_le_pow_left₀ hk'.le hk.2 2
    change f k / (k^2+σ^2) ≤ c*(f k/(k^2+ε^2))
    unfold c
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ f k * (2*ε^2) := mul_le_mul_of_nonneg_left (by linarith) (hp k hk')
      _ = 2*ε^2/σ^2 * f k * σ^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
        (mul_nonneg hc (hp k hk'))
  · have hm := setIntegral_mono_set hu (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact mul_nonneg hc (div_nonneg (hp k hk) (by positivity)))
      (.of_forall fun _ h => Ioc_subset_Ioi_self h : Ioc 0 ε ≤ᵐ[volume] Ioi 0)
    refine hm.trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hf ε hε).2 hc).trans_eq ?_
    unfold c
    field_simp

namespace SpectrumData
variable (h : SpectrumData g t a N)
  (hr : a ≤ r) (hφ : ∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u r = φ k)

include h hr hφ

theorem away (hs : 0 < σ) (hε : 0 < ε) :
    Tendsto (fun b => ∫ k in Ioi ε, density (optical g) a b r k/(k^2+σ^2))
      atTop (𝓝 (∫ k in Ioi ε, k^2*N k*φ k^2/(k^2+σ^2))) := by
  let C := Real.exp (2*(3/a/ε)) * (2+2/(a*ε)^2) / a^2
  have ha := h.speed.radius_pos h.start
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hε).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [eventually_ge_atTop r] with b hb
    exact (((segment h.speed h.start (hr.trans hb)).poisson ⟨hr,hb⟩ hs).1.mono_set
      (Ioi_subset_Ioi hε.le)).1
  · filter_upwards [eventually_ge_atTop r] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk' := hε.trans hk
    obtain ⟨P,ho,_⟩ := h.waves k hk'
    obtain ⟨w,hw,_⟩ := hφ k hk'
    have hp : 0 ≤ density (optical g) a b r k :=
      (segment h.speed h.start (hr.trans hb)).re_nonneg (by simp) ⟨hr,hb⟩
    have he : density (optical g) a b r k ≤ C := by
      refine le_trans ?_ (density_bound h.speed h.start hε (le_of_lt hk) hw ho (hr.trans hb))
      rw [real_density h.speed h.start hw ⟨hr,hb⟩,real_density h.speed h.start hw
        (left_mem_Icc.mpr (hr.trans hb)),hw.1,one_pow]
      exact div_le_div_of_nonneg_right (by
        linarith [hw.field_le_one h.speed h.start hr,sq_nonneg (w.v r)])
        (mul_nonneg (sq_nonneg _) (w.energy_nonneg _))
    change ‖density (optical g) a b r k/(k^2+σ^2)‖ ≤ C * k^(-2:ℝ)
    rw [Real.norm_of_nonneg (by positivity),Real.rpow_neg hk'.le,Real.rpow_two,
      ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (hp.trans he) (by positivity)
      (le_add_of_nonneg_right (sq_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk' := hε.trans hk
    obtain ⟨P,ho,he⟩ := h.waves k hk'
    obtain ⟨w,hw,hv⟩ := hφ k hk'
    have hd := density_limit h.speed h.start hk' hw ho hr
    rw [hv,← he] at hd
    exact hd.div_const _

theorem convergence (hs : 0 < σ) :
    Tendsto (fun b => ∫ k in Ioi 0, density (optical g) a b r k/(k^2+σ^2))
      atTop (𝓝 (∫ k in Ioi 0, k^2*N k*φ k^2/(k^2+σ^2))) := by
  have ha := (h.speed.radius_pos h.start).trans_le hr
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  let ε := δ*σ^2*r^2/(4*π)
  have hε : 0 < ε := by unfold ε; positivity
  have he : π*ε/(σ^2*r^2) = δ/4 := by unfold ε; field_simp
  have hu := cutoff_error (f := fun k => k^2*N k*φ k^2) ha hs hε
    (fun k hk => mul_nonneg (mul_nonneg (sq_nonneg _) (h.pos hk).le) (sq_nonneg _))
    (fun _ hx => h.fatou hx hr hφ)
  rw [he,dist_comm] at hu
  filter_upwards [eventually_ge_atTop r,Metric.tendsto_nhds.mp (h.away hr hφ hs hε)
    (δ/2) (by positivity)] with b hb ht
  have hh := segment h.speed h.start (hr.trans hb)
  have hv := cutoff_error (f := density (optical g) a b r) ha hs hε
    (fun _ _ => hh.re_nonneg (by simp) ⟨hr,hb⟩)
    (fun _ hx => hh.poisson_bound ⟨hr,hb⟩ hx)
  rw [he] at hv
  refine (dist_triangle4 _ (∫ k in Ioi ε, density (optical g) a b r k/(k^2+σ^2))
    (∫ k in Ioi ε, k^2*N k*φ k^2/(k^2+σ^2)) _).trans_lt ?_
  linarith

theorem z_limit (hs : 0 < σ) :
    Tendsto (fun b => (Z (optical g) a b r (Complex.I*σ)).re) atTop
      (𝓝 (2*σ/π*(∫ k in Ioi 0, k^2*N k*φ k^2/(k^2+σ^2)))) := by
  refine ((h.convergence hr hφ hs).const_mul (2*σ/π)).congr' ?_
  filter_upwards [eventually_ge_atTop r] with b hb
  rw [((segment h.speed h.start (hr.trans hb)).poisson ⟨hr,hb⟩ hs).2]
  field_simp

end SpectrumData
end HawkingRadiation.Uniform.Weyl
