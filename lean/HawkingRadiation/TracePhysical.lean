import HawkingRadiation.TraceNesting

/-! # Pass the logarithmic identity to both physical ends -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

variable {e : Exterior} {a b : ℕ → ℝ}

theorem loss_tendsto (p : ∀ n, Piece e (a n) (b n)) (ha : Tendsto a atTop (𝓝 (horizonScale e)))
    (hb : Tendsto b atTop atTop) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => (p n).loss k) atTop
      (𝓝 (-log (unscale (horizonScale e) (exteriorSpectrum e) k))) := by
  have ht := horizonScale_pos e
  have hp := exteriorSpectrum_physical e
  have hs := (hp.transmission_bounds ht k hk).1
  refine Tendsto.neg (Tendsto.log ?_ hs.ne')
  obtain ⟨P,Q,ho,hi,R,hR,he⟩ := hp k hk
  rw [unscale,he,Solution.D,mul_div_cancel₀ _ (by positivity)]
  have ha' : Tendsto (fun n => (p n).lead.B) atTop (𝓝 (horizonScale e)) :=
    ha.congr (fun n => (p n).first.symm)
  have hb' : Tendsto (fun n => (p n).lead.X) atTop atTop :=
    hb.congr (fun n => (p n).last.symm)
  exact transmission_limit ho hi (thermal_speed e ht) ht hk hR
    (fun n => (p n).start.trans_eq (p n).first.symm) ha' hb'
    (fun n => (p n).lead.wave k) (fun n => by rw [FiniteLead.optical,(p n).coeff])

theorem cost_tendsto (he : e.regularOutside) (p : ∀ n, Piece e (a n) (b n))
    (ha : Tendsto a atTop (𝓝 (horizonScale e))) (hb : Tendsto b atTop atTop)
    (hl : Antitone a) (hr : Monotone b) :
    Tendsto (fun n => (p n).cost) atTop (𝓝 (π/2 * ∫ R in Ioi (horizonScale e), density e R)) := by
  have heq : (⋃ n, Ioc (a n) (b n)) = Ioi (horizonScale e) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact (p n).start.trans hn.1
    intro hx
    obtain ⟨n,hn⟩ := ((ha.eventually (gt_mem_nhds hx)).and (hb.eventually
      (eventually_ge_atTop x))).exists
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hm : Monotone (fun n => Ioc (a n) (b n)) :=
    fun _ _ h => Ioc_subset_Ioc (hl h) (hr h)
  have hi := density_integrable e
  rw [← heq] at hi
  have hv := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc) hm hi
  rw [heq] at hv
  exact (hv.const_mul (π/2)).congr (fun n => ((p n).exact_cost he).symm)

theorem physical (he : e.regularOutside) :
    (∫ k in Ioi 0, -log (unscale (horizonScale e) (exteriorSpectrum e) k)) =
      π/2 * ∫ R in Ioi (horizonScale e), density e R := by
  let t := horizonScale e
  let a (n : ℕ) := t + 1/(n+1:ℝ)
  let b (n : ℕ) := t + (n+1:ℝ)
  have ha (n : ℕ) : t < a n := lt_add_of_pos_right _ (by positivity)
  have hab (n : ℕ) : a n ≤ b n := by
    refine add_le_add_right ((div_le_one (by positivity : 0 < (n+1:ℝ))).mpr ?_ |>.trans ?_) t
    · simp
    · simp
  have hl : Antitone a := by
    intro n m h
    unfold a
    gcongr
  have hr : Monotone b := by
    intro n m h
    unfold b
    gcongr
  have ha' : Tendsto a atTop (𝓝 t) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let p (n : ℕ) := piece (ha n) (hab n)
  refine total_limit (fun n => (p n).loss_integrable) (exterior_log_budget e).1
    (.of_forall fun k n => (p n).loss_nonneg k) ?_ (cost_tendsto he p ha' hb hl hr) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using loss_tendsto p ha' hb hk
  intro δ hd n m h
  exact (p n).nested (p m) he (hl h) (hr h) hd

end HawkingRadiation.Uniform.Trace
