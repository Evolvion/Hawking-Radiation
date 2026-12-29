import HawkingRadiation.ImpedanceReal
import HawkingRadiation.Thermal

/-! Fatou gives the physical resolvent bound at any observation radius.
At the wall this bound also implies finite thermal power. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Transfer
open scoped Topology

structure SpectrumData (g : ℝ → ℝ) (t a : ℝ) (N : ℝ → ℝ) : Prop where
  speed : Speed g t
  start : t < a
  waves : ∀ k, 0 < k → ∃ P : Solution g k (Ioi t), Outgoing P ∧ N k = P.N a

variable {a b k t r σ : ℝ} {g N : ℝ → ℝ}

theorem has_spectrum (hg : Speed g t) (ha : t < a) : ∃ N, SpectrumData g t a N := by
  choose P hP using fun k hk => exists_outgoing hg (k := k) hk
  exact ⟨fun k => if h : 0 < k then (P k h).N a else 0,hg,ha,
    fun k hk => ⟨P k hk,hP k hk,by simp [hk]⟩⟩

namespace SpectrumData
variable (h : SpectrumData g t a N)

include h

theorem pos (hk : 0 < k) : 0 < N k := by
  obtain ⟨P,ho,he⟩ := h.waves k hk
  rw [he]
  exact ho.N_pos h.speed.start hk h.start

theorem reflect_wave (k : ℝ) : ∃ w : Wave g k (Ioi t), Reflecting w a :=
  real_wave h.speed h.start k 1 0

theorem fatou (hs : 0 < σ) (hr : a ≤ r) {φ : ℝ → ℝ}
    (hφ : ∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u r = φ k) :
    IntegrableOn (fun k => k^2*N k*φ k^2/(k^2+σ^2)) (Ioi 0) ∧
    (∫ k in Ioi 0, k^2*N k*φ k^2/(k^2+σ^2)) ≤ π/(2*σ*r^2) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (k : ℝ) := k^2*N k*φ k^2/(k^2+σ^2)
  let B (n : ℕ) := r+n
  let F (n : ℕ) (k : ℝ) := density (optical g) a (B n) r k/(k^2+σ^2)
  have hb (n : ℕ) : r ∈ Icc a (B n) := ⟨hr,le_add_of_nonneg_right (by positivity)⟩
  have hh (n : ℕ) := (segment h.speed h.start (hr.trans (hb n).2)).poisson_bound (hb n) hs
  have hi (n : ℕ) : Integrable (F n) μ := (hh n).1
  have hu : Tendsto B atTop atTop := tendsto_atTop_add_const_left _ r tendsto_natCast_atTop_atTop
  have htend : ∀ᵐ k ∂μ, Tendsto (fun n => F n k) atTop (𝓝 (f k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    obtain ⟨P,ho,he⟩ := h.waves k hk
    obtain ⟨w,hw,hv⟩ := hφ k hk
    unfold f
    rw [he,← hv]
    exact ((density_limit h.speed h.start hk hw ho hr).comp hu).div_const _
  have hfat : liminf (fun n => ∫⁻ k, ‖F n k‖ₑ ∂μ) atTop ≤ ENNReal.ofReal (π/(2*σ*r^2)) := by
    apply liminf_le_of_frequently_le'
    refine .of_forall fun n => ?_
    have he (k : ℝ) : ‖F n k‖ = F n k := by
      exact Real.norm_of_nonneg (div_nonneg
        ((segment h.speed h.start (hr.trans (hb n).2)).re_nonneg (by simp) (hb n)) (by positivity))
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp_rw [he]
    exact ENNReal.ofReal_le_ofReal (hh n).2
  have hf : Integrable f μ := integrable_of_tendsto htend (fun n => (hi n).1)
    ((lt_of_le_of_lt hfat ENNReal.ofReal_lt_top).ne)
  refine ⟨hf, ?_⟩
  have hnorm := (lintegral_enorm_le_liminf_of_tendsto htend
    (fun n => (hi n).1.aemeasurable.enorm)).trans hfat
  change (∫ k, f k ∂μ) ≤ π/(2*σ*r^2)
  refine (integral_mono hf hf.norm (fun k => le_abs_self _)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hf.1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hnorm

theorem diagonal (hr : a ≤ r) : DiagonalBound g t a r N := by
  choose w hw using h.reflect_wave
  let φ (k : ℝ) := (w k).u r
  have hf (k : ℝ) (_ : 0 < k) : ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u r = φ k :=
    ⟨w k,hw k,rfl⟩
  have ha := h.speed.radius_pos h.start
  have hp := ha.trans_le hr
  have hu := h.fatou (σ := a/r^2) (by positivity) hr hf
  refine ⟨φ,hf,hu.1,hu.2.trans ?_⟩
  field_simp
  linarith [Real.pi_lt_four]

theorem wall (hs : 0 < σ) :
    IntegrableOn (fun k => k^2*N k/(k^2+σ^2)) (Ioi 0) ∧
    (∫ k in Ioi 0, k^2*N k/(k^2+σ^2)) ≤ π/(2*σ*a^2) := by
  have hf (k : ℝ) (_ : 0 < k) : ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u a = 1 := by
    obtain ⟨w,hw⟩ := h.reflect_wave k
    exact ⟨w,hw,hw.1⟩
  simpa only [one_pow,mul_one] using h.fatou hs le_rfl (φ := fun _ => 1) hf

theorem measurable : AEStronglyMeasurable N (volume.restrict (Ioi 0)) := by
  have hi := (h.wall zero_lt_one).1.1
  have hm : Measurable (fun k : ℝ => (k^2+1^2)/k^2) := by fun_prop
  refine (hi.mul hm.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  simp only [Pi.mul_apply]
  field_simp

theorem finite : FinitePower N := by
  have hi := (h.wall zero_lt_one).1
  have hm : Measurable weight := by unfold weight Spectrum.p; fun_prop
  refine (hi.const_mul (90/π^4)).mono' (h.measurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  have he := Spectrum.exp_sub_one_pos hk'
  have hn := h.pos hk'
  have hu := Real.sum_le_exp_of_nonneg hk'.le 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  rw [Real.norm_of_nonneg (mul_pos hn (weight_pos hk')).le]
  unfold weight Spectrum.p
  field_simp
  linarith [sq_nonneg k]

end SpectrumData
end HawkingRadiation.Uniform.Weyl
