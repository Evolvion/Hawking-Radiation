import HawkingRadiation.LeadingProbe
import HawkingRadiation.LeadingSample

/-! # Comparing compact time tests at a fixed sampling radius -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading
open Heat Heat.Slab

namespace Probe

variable (q : Probe) {L U : ℝ} {K H : ℝ → ℝ}

def Supported (L U : ℝ) : Prop :=
  0 < L ∧ L ≤ U ∧ ∀ u, 0 < u → q.kernel u ≠ 0 → u ∈ Icc L U

theorem cutoff {u : ℝ} (hu : prob q.l q.h u ≤ q.c) : q.kernel u = 0 := by
  rw [kernel,clip,max_eq_right (sub_nonpos.mpr hu),zero_mul,zero_mul]

theorem supported : ∃ L U, q.Supported L U := by
  have hc : Continuous (prob q.l q.h) := by unfold prob; fun_prop
  have h₀ : prob q.l q.h 0 < q.c := by simpa [prob] using q.threshold
  obtain ⟨L,hL,hj⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds h₀))
  have hl := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop q.l.property)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (hl.eventually_lt_const q.threshold)
  refine ⟨L,max L U,hL,le_max_left _ _,?_⟩
  intro u hu hn
  constructor
  · by_contra! h
    exact hn (q.cutoff (le_of_lt (hj (by simpa [dist_zero_right,abs_of_pos hu] using h))))
  · by_contra! h
    have hu' : U ≤ u := (le_max_right _ _).trans h.le
    exact hn (q.cutoff ((mul_le_of_le_one_right (exp_pos _).le
      (sub_le_self _ (exp_pos _).le)).trans (hU u hu').le))

theorem restrict (hs : q.Supported L U) (K : ℝ → ℝ) :
    q.apply K = ∫ u in Icc L U, q.kernel u*K u := by
  have hsub : Icc L U ⊆ Ioi 0 := fun _ h => hs.1.trans_le h.1
  rw [← inter_eq_right.mpr hsub,← setIntegral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  by_cases hm : u ∈ Icc L U
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm]
    have hz : q.kernel u = 0 := by_contra fun hn => hm (hs.2.2 _ hu hn)
    simp [hz]

theorem integrable (hs : q.Supported L U) (hc : ContinuousOn K (Ioi 0)) :
    IntegrableOn (fun u => q.kernel u*K u) (Icc L U) :=
  (q.kernel_cont.continuousOn.mul
    (hc.mono (show Icc L U ⊆ Ioi 0 from fun _ h => hs.1.trans_le h.1))).integrableOn_Icc

theorem le_shift (hs : q.Supported L U) (hk : ContinuousOn K (Ioi 0))
    (hh : ContinuousOn H (Ioi 0)) {ε : ℝ} (he : ∀ u ∈ Icc L U, K u ≤ H u + ε) :
    q.apply K ≤ q.apply H + ε * ∫ u in Icc L U, q.kernel u := by
  rw [q.restrict hs,q.restrict hs,← integral_const_mul,
    ← integral_add (q.integrable hs hh) ((q.kernel_cont.integrableOn_Icc).const_mul _)]
  refine setIntegral_mono_on (q.integrable hs hk)
    ((q.integrable hs hh).add (q.kernel_cont.integrableOn_Icc.const_mul _)) measurableSet_Icc ?_
  intro u hu
  linarith only [mul_le_mul_of_nonneg_left (he u hu) (q.kernel_nonneg (hs.1.trans_le hu.1))]

end Probe

variable {J : ℕ → ℕ} {D : ℕ → ℝ → ℝ} {G K : ℕ → ℝ → ℝ → ℝ}

theorem Sample.compare (s : Sample J D G K) (hj : Tendsto J atTop atTop)
    (hc : ∀ n b, dyad (J n) ≤ b → ContinuousOn (K n b) (Ioi 0))
    (hf : ∀ n, FinitePower (D n)) (q : Probe) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, q.read (G n (dyad j)) ≤ q.apply (Heat.diagonal (D n)) + ε := by
  obtain ⟨L,U,hs⟩ := q.supported
  let M := ∫ u in Icc L U, q.kernel u
  let δ := ε/(1+|M|)
  have hp : 0 < δ := by unfold δ; positivity
  filter_upwards [hj.eventually (eventually_ge_atTop j),
    s.bound _ (dyad_pos j) L U δ hs.1 hs.2.1 hp] with n hn hb
  have ha := dyad_anti hn
  rw [q.represented (s.transform n _ ha)]
  refine (q.le_shift hs (hc n _ ha) (diagonal_continuous (hf n)) hb).trans ?_
  have hd : δ*M ≤ ε :=
    (mul_le_mul_of_nonneg_left ((le_abs_self M).trans
      (le_add_of_nonneg_left zero_le_one)) hp.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  exact add_le_add le_rfl hd

end HawkingRadiation.Leading
