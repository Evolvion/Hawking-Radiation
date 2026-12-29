import HawkingRadiation.ColdBoxSigned
import HawkingRadiation.ColdBoxPhysical
import HawkingRadiation.ColdBoxCascade

/-! # A cold Gaussian test with an exact staircase replacement -/
noncomputable section
namespace HawkingRadiation.Uniform.ColdBox
open Warm Set Filter MeasureTheory Real Transfer
open scoped Topology
open Stair (State)

variable {a b s : ℝ} {x : ℝ → ℝ} {F : ℝ → State} {e : Exterior}

lemma cascade_norm (hx : ∀ t > a, 0 ≤ x t) (h : Cascade x a b F) (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    1 ≤ ‖(F k).1‖ := by
  obtain ⟨p,_,hp⟩ := approximants hx h ha
  exact ge_of_tendsto (hp k hk).norm (.of_forall fun n =>
    (p n).bounded.lower _ (by simp [hk.le]))

lemma cascade_approximation (hs : 0 < s) (hx : ∀ t > a, 0 ≤ x t) (h : Cascade x a b F) (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : Segment a b, (∀ R ∈ Ioo a b, p.v R ≤ x R) ∧
      cost (7.5*s) (probability p.A) ≤ bill s (fun σ => (F σ).1) + ε := by
  obtain ⟨p,hp,hl⟩ := approximants hx h ha
  have ht := tendsto_bill hs (F := fun n σ => (p n).A (Complex.I*σ))
    (f := fun σ => (F σ).1) hl (fun _ hk => cascade_norm hx h ha hk)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  exact ⟨p n,hp n,(cost_bound hs (p n).bounded).trans hn.le⟩

theorem Cascade.signed (ha : horizonScale e < a) (hs : 0 < s)
    (h : Cascade (fun r => 1/thermal e (horizonScale e) r) a b F)
    (hgap : W (7.5*s)*e.τ/8 < threshold (7.5*s) a -
      bill s (fun σ => outgoing 1 b σ (F σ))) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  let x := fun r => 1/thermal e (horizonScale e) r
  have ht := horizonScale_pos e
  have hg := thermal_speed e ht
  have ha' := ht.trans ha
  have hx : ∀ t > a, 0 ≤ x t := fun _ h => one_div_nonneg.mpr (hg.pos (ha.trans h)).le
  let R (n : ℕ) := b+(n+1:ℝ)
  have hR (n : ℕ) : b < R n := lt_add_of_pos_right _ (by positivity)
  have hlim : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ b
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let G (n : ℕ) (k : ℝ) := step 1 b (R n) k (F k)
  have ho (n : ℕ) : Cascade x a (R n) (G n) := by
    refine .next h (hR n) zero_lt_one ?_
    intro r hr
    have hh := (ha.trans_le h.order).trans hr.1
    exact (one_le_div (hg.pos hh)).mpr (hg.le hh)
  let Z (σ : ℝ) := outgoing 1 b σ (F σ)
  have hh (σ : ℝ) (hσ : 0 < σ) :
      Tendsto (fun n => (G n σ).1) atTop (𝓝 (Z σ)) :=
    outgoing_limit (ha'.trans_le h.order) zero_lt_one hσ hlim tendsto_const_nhds
  have hz (σ : ℝ) (hσ : 0 < σ) : 1 ≤ ‖Z σ‖ :=
    ge_of_tendsto (hh σ hσ).norm (.of_forall fun n => cascade_norm hx (ho n) ha' hσ)
  have hl := tendsto_bill hs (F := fun n σ => (G n σ).1) hh hz
  have hm := hl.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hm
  obtain ⟨C,hC,hC'⟩ := exists_between (show bill s Z < threshold (7.5*s) a-W (7.5*s)*e.τ/8 by
    unfold Z; linarith)
  choose p hp hu using fun n => cascade_approximation hs hx (ho n) ha'
    (by positivity : 0 < 1/(n+1:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.eventually_le_const hC)
  exact fixed_gaussian ha (show 0 < 7.5*s by positivity) (b := fun n => R (n+N))
    (fun n => (ho (n+N)).order) (hlim.comp (tendsto_add_atTop_nat N))
    (fun n => p (n+N)) (fun n => hp (n+N))
    (fun n => (hu _).trans (hN (n+N) (Nat.le_add_left _ _))) (by linarith)

end HawkingRadiation.Uniform.ColdBox
