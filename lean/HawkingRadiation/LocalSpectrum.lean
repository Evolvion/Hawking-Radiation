import HawkingRadiation.LocalSpectrumSampling

/-! # Locally uniform spectral rigidity

Test a moving frequency k against a good pair q, k+q from the weighted
L¹ expansion. The adjoint addition inequality transfers the two good
values to k. The auxiliary frequency q=s² is then sent to zero. No
smoothness in frequency of the physical solutions and no uniform bound
on the optical length at the horizon is assumed.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

namespace LocalSpectrum
open Spectrum Transfer HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {k : ℝ} {u : ℕ → ℝ}

def throat (k : ℝ) := b k / AStar

theorem throat_continuous (hk : 0 < k) : ContinuousAt throat k := by
  have hh := (hasDerivAt_q hk).continuousAt
  unfold throat b
  fun_prop

theorem throat_vanish :
    Tendsto (fun s : ℝ => (1+2/s)*throat (s^2)) (𝓝[>] 0) (𝓝 0) := by
  have hu : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (((hu.pow 2).div_const 2).add hu).div_const AStar
  norm_num at hh
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    exact mul_nonneg (by positivity) (div_nonneg (b_pos (sq_pos_of_pos hs')).le AStar_pos.le)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (b_lt_half (sq_pos_of_pos hs')).le AStar_pos.le)
      (by positivity : 0 ≤ 1+2/s)).trans_eq (by field_simp)

/-- Transfer from two nearby good samples, first taking the sequence
limit for each fixed s, then letting s approach zero from the right. -/
theorem squeeze_loss {L : ℕ → ℝ} (hk : 0 < k)
    (h : ∀ s : ℝ, 0 < s → ∃ Q Z : ℕ → ℝ,
      Tendsto Q atTop (𝓝 (throat (s^2))) ∧ Tendsto Z atTop (𝓝 (throat (k+s^2))) ∧
      ∀ n, |Z n-L n| ≤ 2*s*L n+(1+2/s)*Q n) :
    Tendsto L atTop (𝓝 (throat k)) := by
  have hu : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun s : ℝ => throat (k+s^2)) (𝓝[>] 0) (𝓝 (throat k)) := by
    have hh := (hu.pow 2).const_add k
    norm_num at hh
    exact (throat_continuous hk).tendsto.comp hh
  rw [tendsto_order]
  constructor
  · intro l hl
    have hlo := (hu.const_mul 2).const_add 1 |>.mul_const l
    have hhi := hz.sub throat_vanish
    rw [mul_zero,add_zero,one_mul] at hlo
    rw [sub_zero] at hhi
    obtain ⟨s,hs',hs⟩ := ((hlo.eventually_lt hhi hl).and self_mem_nhdsWithin).exists
    have hp : 0 < s := hs
    obtain ⟨Q,Z,hQ,hZ,hh⟩ := h s hp
    filter_upwards [(hZ.sub (hQ.const_mul (1+2/s))).eventually_const_lt hs'] with n hn
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+2*s)
    linarith only [hn,(abs_le.mp (hh n)).2]
  intro l hl
  have hlo := hz.add throat_vanish
  have hhi := (hu.const_mul 2).const_sub 1 |>.mul_const l
  rw [add_zero] at hlo
  rw [mul_zero,sub_zero,one_mul] at hhi
  obtain ⟨s,hs',hs⟩ := ((hlo.eventually_lt hhi hl).and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2))).exists
  obtain ⟨Q,Z,hQ,hZ,hh⟩ := h s hs.1
  filter_upwards [(hZ.add (hQ.const_mul (1+2/s))).eventually_lt_const hs'] with n hn
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-2*s by linarith [hs.2])
  linarith only [hn,(abs_le.mp (hh n)).1]

theorem Moving.loss (h : Moving e u k)
    (sp : SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar)
    (w : ∀ n, Packet (e n) (u n)) :
    Tendsto (fun n => (w n).L/(e n).τ) atTop (𝓝 (throat k)) := by
  apply squeeze_loss h.target
  intro s hs
  obtain ⟨x,hx,hx',hq,hz⟩ := simultaneous sp (fun n => (w n).positive)
    (sq_pos_of_pos hs) h.target h.freq
  let Q n := Packet.make (e n) (hx n)
  let Z n := Packet.make (e n) (add_pos (w n).positive (hx n))
  have hQ : Moving e x (s^2) := ⟨h.trace,sq_pos_of_pos hs,hx'⟩
  have hZ : Moving e (fun n => u n+x n) (k+s^2) :=
    ⟨h.trace,add_pos h.target (sq_pos_of_pos hs),h.freq.add hx'⟩
  refine ⟨_,_,hQ.loss_limit Q hq,hZ.loss_limit Z hz,?_⟩
  intro n
  have hh := addition (w n).inc (Q n).inc (Z n).inc rfl
    (horizonScale_pos (e n)) (Packet.above (e n)) hs
  rw [← sub_div,abs_div,abs_of_pos (e n).temperature.1]
  exact (div_le_div_of_nonneg_right hh (e n).temperature.1.le).trans_eq
    (by unfold Packet.L; ring)

end LocalSpectrum

namespace Cold

open LocalSpectrum HawkingRadiation.Uniform

variable {e : ℕ → Exterior} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
include h he

theorem moving_spectrum {k : ℝ} {u : ℕ → ℝ} (hk : 0 < k) (hu : Tendsto u atTop (𝓝 k)) :
    Tendsto (fun n => (exteriorSpectrum (e n) (u n)-1)/(e n).τ)
      atTop (𝓝 (Spectrum.correction muStar AStar k)) := by
  obtain ⟨hc,hv,hsp⟩ := h.rigidity he
  let x n := if 0 < u n then u n else k
  have hx : u =ᶠ[atTop] x := (hu.eventually_const_lt hk).mono fun n hn =>
    (ite_eq_left hn).symm
  have hx' (n) : 0 < x n := by unfold x; split <;> assumption
  have hm : Moving e x k :=
    ⟨FixedWall.trace_of_core hc (le_refl 60) (h.fixed_mass he (le_refl 60)) hv,hk,hu.congr' hx⟩
  let w n := Packet.make (e n) (hx' n)
  exact (hm.transmission_limit w (hm.loss hsp w)).congr'
    (hx.mono fun n hn => by rw [← hn])

/-- The locally uniform first spectral correction for every cold sequence
attaining the minimum spherical slope. -/
theorem local_spectrum :
    TendstoLocallyUniformlyOn
      (fun n k => (exteriorSpectrum (e n) k-1)/(e n).τ)
      (Spectrum.correction muStar AStar) atTop (Ioi 0) := by
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro k hk
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  have hn := tendsto_fst.comp hv
  have hu := tendsto_snd.comp hv
  have hh := (h.subseq hn).moving_spectrum (he.comp hn) hk (hu.mono_right nhdsWithin_le_nhds)
  have hc := (Spectrum.correction_continuousOn muStar AStar k hk).tendsto.comp hu
  exact (hc.prodMk_nhds hh).mono_right (nhds_le_uniformity _)

end Cold

end HawkingRadiation
