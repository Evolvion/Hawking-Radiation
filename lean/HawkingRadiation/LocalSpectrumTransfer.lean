import HawkingRadiation.LocalSpectrumDenominator

/-! # Equivalence between incoming loss and transmitting correction -/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
namespace LocalSpectrum
open HawkingRadiation.Uniform FixedWall

variable {e : ℕ → Exterior} {u : ℕ → ℝ} {k : ℝ}

structure Moving (e : ℕ → Exterior) (u : ℕ → ℝ) (k : ℝ) : Prop where
  trace : Trace e (horizonScale ∘ e) 60
  target : 0 < k
  freq : Tendsto u atTop (𝓝 k)

namespace Moving

variable (h : Moving e u k) (w : ∀ n, Packet (e n) (u n))

include h

theorem cold : Tendsto (fun n => (e n).τ) atTop (𝓝 0) := by
  have hh := h.trace.limit.const_mul (4*π)
  rw [mul_zero] at hh
  exact hh.congr' (.of_forall fun _ => mul_div_cancel₀ _ (by positivity : 4*π ≠ 0))

theorem wall :
    Tendsto (fun n => (N (e n) (u n)-1)/(e n).τ) atTop (𝓝 (muStar*k/4)) := by
  have hh := (h.trace.moving h.freq h.target).div_const (4*π)
  rw [show π*muStar*k/(4*π) = muStar*k/4 by field_simp] at hh
  apply hh.congr'
  filter_upwards with n
  unfold N
  rw [Function.comp_apply,horizonScale,div_div_eq_mul_div]
  field_simp

omit h in
private theorem normalized {s v : ℕ → ℝ} {x : ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hp : ∀ n, 0 < s n) (hv : Tendsto (fun n => (v n-1)/s n) atTop (𝓝 x)) :
    Tendsto v atTop (𝓝 1) := by
  have hh := (hv.mul hs).add_const 1
  rw [mul_zero,zero_add] at hh
  exact hh.congr' (.of_forall fun n => by rw [div_mul_cancel₀ _ (hp n).ne',sub_add_cancel])

theorem wall_unit : Tendsto (fun n => N (e n) (u n)) atTop (𝓝 1) :=
  normalized h.cold (fun n => (e n).temperature.1) h.wall

theorem bound_event :
    ∀ᶠ n in atTop, |(w n).d-(1-(w n).L)| ≤ horizonScale (e n) *
      Packet.bound (u n) (w n).L (horizonScale (e n)) (N (e n) (u n)) := by
  have hu := h.trace.limit.sqrt.const_mul 2
  rw [sqrt_zero,mul_zero] at hu
  have hv := h.freq.mul (h.trace.limit.mul_const 60)
  rw [zero_mul,mul_zero] at hv
  filter_upwards [h.trace.window,hu.eventually_lt h.freq h.target,
    hv.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn h₁ h₂
  exact (w n).residual hn h₁.le h₂.le

theorem bound_limit {l : ℕ → ℝ} {L : ℝ} (hl : Tendsto l atTop (𝓝 L)) :
    Tendsto (fun n => Packet.bound (u n) (l n) (horizonScale (e n)) (N (e n) (u n)))
      atTop (𝓝 (2*Packet.slopeBound k*√L)) := by
  have hh : Continuous Packet.slopeBound := by unfold Packet.slopeBound; fun_prop
  have hs := hh.continuousAt.tendsto.comp h.freq
  have hv := (((hs.pow 2).add (((h.freq.pow 2).const_mul 2).mul h.wall_unit)).mul h.trace.limit)
  rw [mul_zero] at hv
  have he := (((hs.const_mul 2).mul hl.sqrt).add hv)
  rw [add_zero] at he
  exact he

theorem loss_small (hd : Tendsto (fun n => (w n).d) atTop (𝓝 1)) :
    Tendsto (fun n => (w n).L) atTop (𝓝 0) := by
  have hh := h.trace.limit.mul (h.bound_limit (tendsto_const_nhds (x := (1:ℝ))))
  rw [zero_mul] at hh
  have hv := ((hd.const_sub 1).add hh)
  rw [sub_self,add_zero] at hv
  refine squeeze_zero' (.of_forall fun n => (w n).mem.1) ?_ hv
  filter_upwards [h.bound_event w] with n hn
  have hp := (w n).positive
  have hu : Packet.bound (u n) (w n).L (horizonScale (e n)) (N (e n) (u n)) ≤
      Packet.bound (u n) 1 (horizonScale (e n)) (N (e n) (u n)) := by
    unfold Packet.bound Packet.slopeBound
    gcongr
    exact (w n).mem.2
  have hi := mul_le_mul_of_nonneg_left hu (horizonScale_pos (e n)).le
  change (w n).L ≤ 1 - (w n).d + horizonScale (e n) *
    Packet.bound (u n) 1 (horizonScale (e n)) (N (e n) (u n))
  linarith only [hi,(abs_le.mp hn).2]

theorem error (hl : Tendsto (fun n => (w n).L) atTop (𝓝 0)) :
    Tendsto (fun n => ((w n).d-(1-(w n).L))/(e n).τ) atTop (𝓝 0) := by
  have hb := (h.bound_limit hl).div_const (4*π)
  rw [sqrt_zero,mul_zero,zero_div] at hb
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hb
  filter_upwards [h.bound_event w] with n hn
  rw [Function.comp_apply,abs_div,abs_of_pos (e n).temperature.1,div_le_iff₀ (e n).temperature.1]
  exact hn.trans_eq (by unfold horizonScale; ring)

theorem loss_limit
    (hd : Tendsto (fun n => (exteriorSpectrum (e n) (u n)-1)/(e n).τ)
      atTop (𝓝 (Spectrum.correction muStar AStar k))) :
    Tendsto (fun n => (w n).L/(e n).τ) atTop (𝓝 (Spectrum.b k/AStar)) := by
  have hD := normalized h.cold (fun n => (e n).temperature.1) hd
  have h₀ : Tendsto (fun n => (w n).d) atTop (𝓝 1) := by
    have hh := h.wall_unit.div hD one_ne_zero
    rw [div_one] at hh
    exact hh.congr' (.of_forall fun n => (w n).denominator.symm)
  have he := h.error w (h.loss_small w h₀)
  have hj := he.sub ((h.wall.sub hd).div hD one_ne_zero)
  rw [Spectrum.correction,div_one,sub_add_cancel_left,zero_sub,neg_neg] at hj
  apply hj.congr'
  filter_upwards [hD.eventually_const_lt zero_lt_one] with n hn
  simp only [Pi.div_apply,(w n).denominator]
  have hp := (e n).temperature.1
  field_simp
  ring

theorem transmission_limit
    (hl : Tendsto (fun n => (w n).L/(e n).τ) atTop (𝓝 (Spectrum.b k/AStar))) :
    Tendsto (fun n => (exteriorSpectrum (e n) (u n)-1)/(e n).τ)
      atTop (𝓝 (Spectrum.correction muStar AStar k)) := by
  have h₀ : Tendsto (fun n => (w n).L) atTop (𝓝 0) := by
    have hh := hl.mul h.cold
    rw [mul_zero] at hh
    exact hh.congr' (.of_forall fun n => div_mul_cancel₀ _ (e n).temperature.1.ne')
  have he := h.error w h₀
  have hh := (he.mul h.cold).add (h₀.const_sub 1)
  rw [mul_zero,sub_zero,zero_add] at hh
  have hd : Tendsto (fun n => (w n).d) atTop (𝓝 1) := by
    exact hh.congr' (.of_forall fun n => by rw [div_mul_cancel₀ _ (e n).temperature.1.ne',
      sub_add_cancel])
  have hj := ((h.wall.add hl).sub he).div hd one_ne_zero
  rw [sub_zero,div_one,← Spectrum.correction] at hj
  apply hj.congr'
  filter_upwards [hd.eventually_const_lt zero_lt_one] with n hn
  simp only [Pi.div_apply,(w n).formula]
  have hp := (e n).temperature.1
  field_simp
  ring

end Moving
end LocalSpectrum

end HawkingRadiation
