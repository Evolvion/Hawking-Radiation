import HawkingRadiation.Minimum
import HawkingRadiation.PerturbedSupport

/-! # Equality of the support inequality for every calibration -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation
open Support

variable {ι : Type*} {φ : Filter ι} {e : ι → Exterior} {l A μ δ ρ : ℝ}

theorem ColdLimit.inner_score (h : ColdLimit e φ A μ)
    (hl : l ∈ Icc (59/100:ℝ) (63/100)) {a : ι → ℝ} (ha : ∀ᶠ i in φ, 1 < a i)
    (ha' : Tendsto a φ (𝓝 1)) (hA : Tendsto (fun i => (e i).A (a i)) φ (𝓝 A)) :
    Tendsto (fun i => (e i).score l (a i) ((e i).Z (a i))) φ
      (𝓝 (log 2 + l * log A - K l (1/4))) ∧
    Tendsto (fun i => G l ((e i).c (a i) ((e i).Z (a i)))) φ (𝓝 (G l (1/4))) := by
  obtain ⟨hf,hZ⟩ := charge_at_inner h.temperature h.positive ha ha' hA
  have hL : Tendsto (fun i => (e i).L (a i) ((e i).Z (a i))) φ (𝓝 2) := by
    have hu := (ha'.mul (hf.const_sub 1)).add (hZ.div ha' one_ne_zero)
    norm_num [Exterior.L,Exterior.M,Pi.div_def] at hu ⊢
    exact hu
  have hc : Tendsto (fun i => (e i).c (a i) ((e i).Z (a i))) φ (𝓝 (1/4)) := by
    have hu := hZ.div (hL.pow 2) (by norm_num)
    norm_num at hu
    exact hu
  have hr : (1/4 : ℝ) ∈ Icc 0 (1/4) := by norm_num
  have hk := (hasDerivAt_K hl hr).continuousAt.tendsto.comp hc
  exact ⟨((hL.log (by norm_num)).add ((hA.log h.positive.ne').const_mul l)).sub hk,
    (hasDerivAt_G hl hr).continuousAt.tendsto.comp hc⟩

private theorem linear_zero {b d : ℝ}
    (h : ∀ δ : ℝ, |δ| ≤ 1/10000 → δ*b + d*δ^2 ≤ 0) : b = 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx := ht.const_mul d
  rw [mul_zero] at hx
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) (1/10000) := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const
      (by norm_num : (0:ℝ)<1/10000)] with t h₁ h₂
    exact ⟨h₁,h₂.le⟩
  apply le_antisymm
  · have hh := hx.const_add b
    rw [add_zero] at hh
    refine le_of_tendsto hh ?_
    filter_upwards [hf] with t hs
    apply le_of_mul_le_mul_left _ hs.1
    have hu := h t (by rw [abs_of_pos hs.1]; exact hs.2)
    linarith only [hu]
  · have hh := hx.const_sub b
    rw [sub_zero] at hh
    refine ge_of_tendsto hh ?_
    filter_upwards [hf] with t hs
    apply le_of_mul_le_mul_left _ hs.1
    have hu := h (-t) (by rw [abs_neg,abs_of_pos hs.1]; exact hs.2)
    linarith only [hu]

theorem ColdLimit.perturbation [φ.NeBot] (h : ColdLimit e φ A μ)
    (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hm : μ < 3) (hd : |δ| ≤ 1/10000) :
    δ * displacement l A + 1000000 * log A * δ^2 ≤ slack l μ A := by
  obtain ⟨a,ha,ha',hA⟩ := h.inner
  obtain ⟨b,hb,hM⟩ := h.outer
  obtain ⟨hi,hg⟩ := h.inner_score hl ha ha' hA
  have hlog := hA.log h.positive.ne'
  have hu := (hi.add ((hlog.add hg).const_mul δ)).add (hlog.const_mul (1000000*δ^2))
  have hv := hM.log (zero_lt_one.trans_le h.mass_ge_one).ne'
  have hh : log 2 + l*log A - K l (1/4) + δ*(log A+G l (1/4)) +
      1000000*δ^2*log A ≤ log μ := by
    refine le_of_tendsto_of_tendsto hu hv ?_
    filter_upwards [ha,ha'.eventually_lt_const (by norm_num : (1:ℝ)<60),
      hb.eventually (eventually_ge_atTop 60),hM.eventually_lt_const hm] with i hi ha₁ hb₁ hm₁
    exact (e i).perturbed_bound hl hd hi (ha₁.le.trans hb₁)
      ⟨(e i).Z_nonneg _,le_rfl⟩ hb₁ hm₁.le
  unfold slack displacement
  linarith only [hh]

theorem ColdLimit.support_contact [φ.NeBot] (h : ColdLimit e φ A μ)
    (hl : l ∈ Icc (59/100:ℝ) (63/100)) (he : slack l μ A = 0) :
    A = core l ∧ μ = mass l := by
  have hm := zero_lt_one.trans_le h.mass_ge_one
  have hm' : μ < 3 := by
    have ha := mul_nonpos_of_nonneg_of_nonpos (by linarith [hl.1] : 0 ≤ l)
      (log_nonpos h.positive.le h.lapse_le_one)
    have hk := (K_bounds hl (by norm_num : (0:ℝ) ≤ 1/4)).1
    have hu : μ ≤ 2 := (log_le_log_iff hm (by norm_num)).mp (by
      unfold slack at he
      linarith only [ha,hk,he])
    linarith only [hu]
  have hz : displacement l A = 0 := linear_zero (d:=1000000*log A) fun δ hd =>
    (h.perturbation hl hm' hd).trans_eq he
  constructor
  · rw [core,← exp_log h.positive]
    congr 1
    unfold displacement at hz
    linarith only [hz]
  · simpa only [he,hz,mul_zero,add_zero,exp_zero,mul_one] using mass_of_slack l hm (A:=A)

end HawkingRadiation
