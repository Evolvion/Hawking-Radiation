import HawkingRadiation.WarmImaginaryLimit

/-! A finite criterion: only the signed bill for the exact imaginary-axis
matrix products remains, with no numerical assumption about a physical
exterior or its transmission. -/
noncomputable section
namespace HawkingRadiation.Uniform.Warm
open Set Filter MeasureTheory Real
open scoped Topology
open Stair (State)

variable {a b x y v : ℝ} {F : ℝ → State} {e : Exterior}

lemma cascade_norm (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) {k : ℝ} (hk : 0 < k) :
    1 ≤ ‖(F k).1‖ := by
  obtain ⟨p,_,hp⟩ := approximants hx h ha
  exact ge_of_tendsto (hp k hk).norm (.of_forall fun n =>
    (p n).bounded.lower _ (by simp [hk.le]))

lemma cascade_approximation (hx : 0 < x) (h : Cascade x a b F) (ha : 1 < a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : Segment a b, (∀ R ∈ Ioo a b, p.v R ≤ density x R) ∧
      cost 7.5 (probability p.A) ≤ bill (fun σ => (F σ).1) + ε := by
  obtain ⟨p,hp,hl⟩ := approximants hx h ha
  have ht := tendsto_bill (F := fun n σ => (p n).A (Complex.I*σ))
    (f := fun σ => (F σ).1) hl (fun _ hk => cascade_norm hx h ha hk)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  exact ⟨p n,hp n,(cost_bound (p n).bounded).trans hn.le⟩

theorem Plan.signed (h : Plan x b F) (hv : 0 < v) (hv' : v ≤ x/(4*π))
    (hx : 0 < x) (hτ : e.τ ∈ Icc x y)
    (hgap : W 7.5*y/8 < threshold 7.5 (y/(4*π)) - bill (fun σ => outgoing v b σ (F σ))) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  obtain ⟨L,U,hL,ha,hu,hf⟩ := h.truncate
  let R (n : ℕ) := b+(n+1:ℝ)
  have hR (n : ℕ) : b < R n := lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ b
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let G (n : ℕ) (k : ℝ) := step v b (R n) k (U n k)
  have hg (n : ℕ) : Cascade x (L n) (R n) (G n) :=
    .next (hu n) (hR n) hv (fun _ hw => hv'.trans (Stair.tail_le hx (h.order.trans hw.1)))
  let Z (σ : ℝ) := outgoing v b σ (F σ)
  have hh (σ : ℝ) (hs : 0 < σ) :
      Tendsto (fun n => (G n σ).1) atTop (𝓝 (Z σ)) :=
    outgoing_limit h.order hv hs ht (hf σ hs)
  have hz (σ : ℝ) (hs : 0 < σ) : 1 ≤ ‖Z σ‖ :=
    ge_of_tendsto (hh σ hs).norm (.of_forall fun n => cascade_norm hx (hg n) (hL n) hs)
  have hl := tendsto_bill (F := fun n σ => (G n σ).1) hh hz
  have hm := hl.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hm
  obtain ⟨C,hC,hC'⟩ := exists_between (show bill Z < threshold 7.5 (y/(4*π))-W 7.5*y/8 by
    unfold Z; linarith)
  choose p hp hu using fun n => cascade_approximation hx (hg n) (hL n)
    (by positivity : 0 < 1/(n+1:ℝ))
  have hc : ∀ᶠ n in atTop, cost 7.5 (probability (p n).A) ≤ C :=
    (hm.eventually_le_const hC).mono fun n hn => (hu n).trans hn
  obtain ⟨n,hn⟩ := hc.exists
  have hn' : 0 ≤ C := by
    refine le_trans ?_ hn
    rw [cost,neg_nonneg]
    refine setIntegral_nonpos measurableSet_Ioi ?_
    intro k _
    have hr := (p n).bounded.probability_range k
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (log_nonpos hr.1.le hr.2)
  exact gaussian_interval (by norm_num : (0:ℝ) < 7.5) hn' hx hτ hL ha ht p hp hc.frequently
    (by linarith)

end HawkingRadiation.Uniform.Warm
