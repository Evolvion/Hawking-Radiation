import HawkingRadiation.FreedomAngularGrowth

/-! # The angular contribution is uniformly quadratic

The estimates use the fixed lapse lower bound away from the added layer,
and remain valid for sequences with vanishing horizon lapse.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom
open Angular HawkingRadiation.Uniform

namespace Barrier

def constant (α : ℝ) : ℝ := 8*9216^2/α^2 + 10000^2/α^4

theorem nonneg (α : ℝ) : 0 ≤ constant α := by unfold constant; positivity

variable {e : Exterior} {α μ Λ w B : ℝ} (h : Barrier e α μ)
include h

theorem mode (hw : 0 < w) (hΛ : 2 ≤ Λ) (z : Scattering e Λ w B) :
    Λ^2 ≤ constant α*w^2*(B+2*w^2) := by
  have ha := h.positive
  have hc := nonneg α
  have hB := z.lower
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  have hΛ' : 0 < Λ := by linarith
  rcases le_total (w^2) (α^2/10000*Λ) with hs|hs
  · obtain ⟨L,R,hc⟩ := h.turning hw hΛ hs
    obtain ⟨X,hX,hq,hu⟩ := hc.transfer hΛ'.le hw z
    have hc' : Column X L R := ⟨hc,hX,hq⟩
    have he := pow_le_pow_left₀ (mul_nonneg ha.le hΛ'.le) (h.growth hc' hw hΛ hs) 2
    have hi := mul_le_mul_of_nonneg_left hu (sq_nonneg (9216*w))
    have hh : Λ^2 ≤ 8*9216^2/α^2*w^2*B := by
      field_simp
      linarith only [he,hi]
    refine hh.trans ?_
    have hf : 8*9216^2/α^2 ≤ constant α := le_add_of_nonneg_right (by positivity)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hh : Λ^2 ≤ 10000^2/α^4*w^2*w^2 := by
      have hu := pow_le_pow_left₀ (by positivity) hs 2
      field_simp
      linarith only [hu]
    have hf : 10000^2/α^4 ≤ constant α := le_add_of_nonneg_left (by positivity)
    refine hh.trans ?_
    gcongr
    linarith [sq_nonneg w]

theorem bound : Bound (spectrum e) (constant α) 1 := by
  intro l hl w hw
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl₀ := zero_lt_one.trans_le hl'
  have he : 2 ≤ eigen l := by unfold eigen; nlinarith
  obtain ⟨z⟩ := Angular.scattering e (eigen l) hw
  have hb : 0 < energy e (eigen l) w + 2*w^2 := by
    linarith only [z.lower,sq_pos_of_pos hw]
  change 4*w^2/(energy e (eigen l) w+2*w^2)/(4*w^2) ≤ _
  rw [div_right_comm,div_self (by positivity),div_le_div_iff₀ hb (by positivity),one_mul]
  have hc := nonneg α
  refine le_trans ?_ ((h.mode hw he z).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) hb.le))
  rw [show (l:ℝ)^4 = ((l:ℝ)^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (by unfold eigen; nlinarith) 2

theorem pointwise {k : ℝ} (hk : 0 < k) :
    higher (spectrum e) (horizonScale e*k)*weight k ≤ factor*constant α*e.τ^2*planck k := by
  have hp := weight_pos hk
  have hc := nonneg α
  have hf := factor_nonneg
  have ht := e.temperature.1
  have hh := horizonScale_pos e
  have hw : horizonScale e*k ≤ e.τ*k := by
    refine mul_le_mul_of_nonneg_right ?_ hk.le
    rw [horizonScale,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right ht.le (by linarith [Real.pi_gt_three])
  have hw' := hw.trans (mul_le_of_le_one_left hk.le e.temperature.2)
  refine (mul_le_mul_of_nonneg_right (h.bound.sum_le (mul_pos hh hk)) hp.le).trans ?_
  calc
    _ ≤ factor*(constant α*(e.τ*k)^2*(k+1)^2)*weight k := by gcongr
    _ = _ := by unfold planck; ring

theorem quadratic :
    Angular.power e - sphericalPower e ≤ factor*constant α*e.τ^2*budget := by
  have hm := higher_measurable (spectrum e)
  have hp : Measurable weight := by unfold weight HawkingRadiation.Spectrum.p; fun_prop
  have hi : IntegrableOn (fun k => higher (spectrum e) (horizonScale e*k)*weight k) (Ioi 0) := by
    refine (planck_integrable.const_mul (factor*constant α*e.τ^2)).mono'
      (Measurable.aestronglyMeasurable ((hm.comp
        (show Measurable (fun k => horizonScale e*k) by fun_prop)).mul hp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (higher_nonneg _ (mul_pos (horizonScale_pos e) hk))
      (weight_pos hk).le)]
    exact h.pointwise hk
  rw [Angular.power,totalP,sphericalPower,add_sub_cancel_left,budget,← integral_const_mul]
  exact setIntegral_mono_on hi (planck_integrable.const_mul _) measurableSet_Ioi
    (fun _ hk => h.pointwise hk)

end Barrier

theorem angular_limit {e : ℕ → Exterior} {u R b : ℕ → ℝ} {K : ℝ}
    (hm : ∀ n, Match (e n) (u n) (R n) (b n)) (hu : Tendsto u atTop (𝓝[>] 0))
    (hr : ∀ n, |R n-1|+|b n-1|+|(e n).τ-u n| ≤ K*(u n)^3) :
    Tendsto (fun n => (Angular.power (e n)-sphericalPower (e n))/(e n).τ) atTop (𝓝 0) := by
  have ht := (tendsto_nhdsWithin_iff.mp hu).1
  have hz : Tendsto (fun n => K*(u n)^3) atTop (𝓝 0) := by
    simpa using (ht.pow 3).const_mul K
  have hc : Tendsto (fun n => (e n).τ) atTop (𝓝 0) := by
    have hh := ht.add hz
    rw [add_zero] at hh
    refine tendsto_const_nhds.squeeze hh (fun n => (e n).temperature.1.le) ?_
    intro n
    dsimp only [Pi.add_apply]
    linarith only [hr n,abs_nonneg (R n-1),abs_nonneg (b n-1),le_abs_self ((e n).τ-u n)]
  have hR : ∀ᶠ n in atTop, R n ∈ Icc (0.99:ℝ) 1.01 := by
    filter_upwards [hz.eventually_lt_const (by norm_num : (0:ℝ) < 0.01)] with n hn
    have he : |R n-1| ≤ 0.01 := by
      linarith only [hr n,hn,abs_nonneg (b n-1),abs_nonneg ((e n).τ-u n)]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  have hl := (hc.const_mul (factor*Barrier.constant (AStar/2))).mul_const budget
  rw [mul_zero,zero_mul] at hl
  refine squeeze_zero' (.of_forall fun n => div_nonneg
    (Angular.power_nonneg (e n)) (e n).temperature.1.le) ?_ hl
  filter_upwards [hu.eventually reference_matching,hu.eventually (Layer.parameter_spec lStar_mem),
    hR] with n hn hp hs
  obtain ⟨δ,μ,hv⟩ := hn
  obtain ⟨M,hb⟩ := (hm n).barrier hs hv hp.1
  rw [div_le_iff₀ (e n).temperature.1]
  exact hb.quadratic.trans_eq (by ring)

end HawkingRadiation.Freedom
