import HawkingRadiation.WarmBudget

/-! # The cap on an exterior cut at a fixed positive radius

On the right use the outgoing wave. On the left leave a free lead at
the fixed radius, accepting a one-sided comparison with the horizon.
-/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox
open Transfer Complex

variable {g : ℝ → ℝ} {a t k s C : ℝ} {b : ℕ → ℝ}
  {P Q : Solution g k (Ioi t)}

private theorem wall_projection (ho : Outgoing P) (ht : 0 < t) (ha : t < a) :
    ‖rightWave P a‖^2 * (4*a^2*k^2) = normSq (P.F a)+normSq (P.B a)+2*(k*a)^2 := by
  rw [← normSq_eq_norm_sq,rightWave,normSq_mul,normSq_div,normSq_ofReal,
    show normSq 2 = 4 by norm_num [normSq_apply]]
  have he := ho.area ht.le ha
  simp only [Solution.F,Solution.B,normSq_apply,wedge,sub_re,sub_im,mul_re,mul_im,I_re,I_im,
    ofReal_re,ofReal_im,neg_re,neg_im] at he ⊢
  linear_combination 2*a^2*k^2*he

private theorem fixed_cap (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (ha : t < a)
    (hk : 0 < k) {R : ℝ} (hR : t < R) :
    (1/‖rightWave P a‖^2)/(4*a^2*k^2) ≤ P.D Q R := by
  rw [← div_mul_eq_div_div,P.D_eq Q ht hk,P.W_eq Q ht.le hR ha]
  refine one_div_le_one_div_of_le (ho.W_pos hi ht hk ha) ?_
  rw [wall_projection ho ht ha,Solution.W,normSq_identity,ho.row_det ht.le ha,hi.area ht ha]
  have ha' := ht.trans ha
  have hh : (t/a)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ha').mpr ha.le)
  linarith only [(hi.contracts ht ha).row_bound (P.F a) (P.B a),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (k*a))]

private theorem fixed_limit (ho : Outgoing P) (ht : 0 < t) (ha : t < a)
    (hg : Speed g t) (hk : 0 < k) (hb : Tendsto b atTop atTop)
    (p : ∀ n, LeadFlow a (b n) (k:ℂ)) (hv : ∀ n, (p n).v = fun r => 1/g r) :
    Tendsto (fun n => 1/‖(p n).a (b n)‖^2) atTop (𝓝 (1/‖rightWave P a‖^2)) := by
  have hw := outgoing_parts ho hg hk
  have h₁ (n : ℕ) := (p n).lower (by simp) _ (right_mem_Icc.mpr (p n).order)
  have h₂ (n : ℕ) := (p n).flux (by simp) _ (right_mem_Icc.mpr (p n).order)
  have h₃ (n : ℕ) : ‖(p n).b (b n)‖ ≤ ‖(p n).a (b n)‖ := by
    nlinarith [h₁ n,h₂ n,norm_nonneg ((p n).b (b n))]
  have hl : Tendsto (fun n => ‖rightWave P a‖/‖(p n).a (b n)‖) atTop (𝓝 1) := by
    refine (hw.2.comp hb).congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ (hw.1.comp hb))
    intro n
    let A := (p n).a (b n)
    let B := (p n).b (b n)
    have hA := zero_lt_one.trans_le (h₁ n)
    have he := abs_norm_sub_norm_le (A*rightWave P (b n))
      (A*rightWave P (b n)-B*leftWave P (b n))
    rw [sub_sub_cancel,norm_mul,norm_mul,finite_pairing P ht.le ha (p n) (hv n)] at he
    rw [Function.comp_apply,Real.dist_eq, ← mul_div_cancel_left₀ ‖rightWave P (b n)‖ hA.ne',
      ← sub_div,abs_div,abs_of_pos hA,div_le_iff₀' hA]
    exact he.trans (mul_le_mul_of_nonneg_right (h₃ n) (norm_nonneg _))
  have hn : ‖rightWave P a‖ ≠ 0 := by
    intro hz
    have hh := wall_projection ho ht ha
    rw [hz] at hh
    have ha' := ht.trans ha
    nlinarith only [hh,normSq_nonneg (P.F a),normSq_nonneg (P.B a),sq_pos_of_pos (mul_pos hk ha')]
  have hu := (hl.pow 2).div_const (‖rightWave P a‖^2)
  rw [one_pow] at hu
  refine hu.congr fun n => ?_
  rw [div_pow,div_right_comm,div_self (pow_ne_zero 2 hn)]

variable {e : Exterior}

private theorem fixed_segments (ha : horizonScale e < a) (hab : ∀ n, a ≤ b n)
    (hb : Tendsto b atTop atTop) :
    ∃ (q : ∀ n, Segment a (b n)) (G : ℝ → ℝ),
      (∀ n, ContinuousOn (q n).v (Icc a (b n))) ∧
      (∀ n, (q n).v = fun r => 1/thermal e (horizonScale e) r) ∧
      (∀ k > 0, Tendsto (fun n => probability (q n).A k) atTop (𝓝 (G k))) ∧
      (∀ k > 0, G k/(4*a^2*k^2) ≤ exteriorSpectrum e k) := by
  let t := horizonScale e
  have ht := horizonScale_pos e
  let v (r : ℝ) := 1/thermal e t r
  have hg := thermal_speed e ht
  have hc (n : ℕ) : ContinuousOn v (Icc a (b n)) := fun r hr =>
    (continuousAt_const.div (hg.diff (ha.trans_le hr.1)).continuousAt
      (hg.pos (ha.trans_le hr.1)).ne').continuousWithinAt
  have hv (n : ℕ) (r : ℝ) (hr : r ∈ Ioo a (b n)) : 0 ≤ v r :=
    one_div_nonneg.mpr (hg.pos (ha.trans hr.1)).le
  choose wave hw using fun n => finite_wave (hg.radius_pos ha) (hab n) v (hc n) (hv n)
  have hf (n : ℕ) : ∃ V : ℝ, 0 ≤ V ∧ ∀ r ∈ Ioo a (b n), v r ≤ V := by
    obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc n)
    refine ⟨V,(norm_nonneg _).trans (hV _ (left_mem_Icc.mpr (hab n))),?_⟩
    intro r hr
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hV r (Ioo_subset_Icc_self hr))
  let q : ∀ n, Segment a (b n) := fun n => ⟨v,wave n,hw n,hf n⟩
  have hh (k : ℝ) : ∃ c : ℝ, 0 < k → Tendsto (fun n => probability (q n).A k) atTop (𝓝 c) ∧
      c/(4*a^2*k^2) ≤ exteriorSpectrum e k := by
    by_cases hk : 0 < k
    · obtain ⟨P,Q,ho,hi,R,hR,he⟩ := exteriorSpectrum_physical e k hk
      refine ⟨_,fun _ => ⟨fixed_limit ho ht ha hg hk hb (fun n => wave n k)
        (fun n => hw n k),?_⟩⟩
      rw [he]
      exact fixed_cap ho hi ht ha hk hR
    exact ⟨0,fun h => (hk h).elim⟩
  choose G hG using hh
  exact ⟨q,G,hc,fun _ => rfl,fun k hk => (hG k hk).1,fun k hk => (hG k hk).2⟩

theorem fixed_gaussian (ha : horizonScale e < a) (hs : 0 < s) (hab : ∀ n, a ≤ b n)
    (hb : Tendsto b atTop atTop) (p : ∀ n, Segment a (b n))
    (hv : ∀ n r, r ∈ Ioo a (b n) → (p n).v r ≤ 1/thermal e (horizonScale e) r)
    (hc : ∀ n, cost s (probability (p n).A) ≤ C)
    (hgap : W s*e.τ/8 < threshold s a-C) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  obtain ⟨q,G,hq,hu,hlim,hcap⟩ := fixed_segments ha hab hb
  have hm (n : ℕ) : cost s (probability (p n).A) ∈ Icc 0 C := by
    refine ⟨?_,hc n⟩
    rw [cost,neg_nonneg]
    refine setIntegral_nonpos measurableSet_Ioi ?_
    intro k _
    have hr := (p n).bounded.probability_range k
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (Real.log_nonpos hr.1.le hr.2)
  obtain ⟨c,hc',φ,hφ',hφ⟩ := isCompact_Icc.tendsto_subseq hm
  refine gaussian_limit hs ((horizonScale_pos e).trans ha)
    (a := fun _ => a) (b := b ∘ φ) (fun n => p (φ n)) (fun n => q (φ n))
    (fun n => hq (φ n)) ?_ ?_ hφ hcap (exteriorSpectrum_integrable e)
    (by linarith only [hgap,hc'.2])
  · intro n r hr
    rw [hu]
    exact hv _ _ hr
  intro k hk
  exact (hlim k hk).comp hφ'.tendsto_atTop

end HawkingRadiation.Uniform.ColdBox
