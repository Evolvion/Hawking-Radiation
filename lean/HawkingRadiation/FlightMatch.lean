import HawkingRadiation.Flight
import HawkingRadiation.IncomingLimit

/-! # Choosing matching radii from fixed-interval optical depths

Two radii near one bound the lapse on their whole interval. The mean
value theorem puts the reciprocal optical speed below the average
there. Minimizing the sum of the four errors up to 1/(n+1) gives a
single sequence of radii, with no rate assumptions at fixed radii.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation

theorem Exterior.flight_mean (e : Exterior) {t a b ρ : ℝ} (ht : 0 < t)
    (ha : 1 < a) (hab : a < b) (hb : b ≤ ρ) :
    ∃ d ∈ Ioo a b, e.flight t ρ d ≤ e.flight t ρ a ∧
      t / e.g d ≤ e.flight t ρ a / (b-a) := by
  have hρ := (ha.trans hab).trans_le hb
  obtain ⟨d,hd,he⟩ := exists_hasDerivAt_eq_slope (e.flight t ρ) (fun r => -(t/e.g r)) hab
    ((e.flight_continuous t hρ).mono fun _ h => ha.trans_le h.1)
    (fun _ h => e.dflight hρ (ha.trans h.1))
  refine ⟨d,hd,((e.flight_strictAnti ht hρ) ha (ha.trans hd.1) hd.1).le,?_⟩
  have hpos := e.flight_nonneg ht (ha.trans hab) hb
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
  rw [le_div_iff₀ (sub_pos.mpr hab)]
  linarith only [he,hpos]

namespace Throat

variable {e : ℕ → Exterior} {t d ρ r a : ℕ → ℝ} {A : ℝ}

theorem Flight.of_integral (ht : ∀ n, 0 < t n) (hd : ∀ n, d n ∈ Ioc 1 (ρ n))
    (hz : Tendsto (fun n => (e n).flight (t n) (ρ n) (d n)) atTop (𝓝 0)) :
    Flight e t d ρ := by
  have h := fun n => (e n).inward_to (ht n) (hd n).1 (hd n).2
  choose Y hY using fun n => (h n).2
  exact ⟨_,Y,hz,fun n => ⟨(h n).1,hY n⟩⟩

private theorem select_zero {D : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
    (hne : ∀ n, (D n).Nonempty) (hpos : ∀ n, ∀ x ∈ D n, 0 ≤ F n x)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ x ∈ D n, F n x < ε) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ D n) ∧ Tendsto (fun n => F n (d n)) atTop (𝓝 0) := by
  let G := fun n => F n '' D n
  have hn : ∀ n, (G n).Nonempty := fun n => (hne n).image _
  have h₀ (n : ℕ) : 0 ∈ lowerBounds (G n) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hpos n x hx
  have hi : Tendsto (fun n => sInf (G n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · exact fun _ hy => Eventually.of_forall fun n => hy.trans_le (le_csInf (hn n) (h₀ n))
    · intro ε he
      filter_upwards [hsmall ε he] with n hn'
      obtain ⟨x,hx,hs⟩ := hn'
      exact (csInf_le ⟨0,h₀ n⟩ ⟨x,hx,rfl⟩).trans_lt hs
  have hs (n : ℕ) : ∃ x ∈ D n, F n x < sInf (G n) + 1/(n+1:ℝ) := by
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt (hn n)
      (lt_add_of_pos_right _ (by positivity : 0 < 1/(n+1:ℝ)))
    exact ⟨x,hx,h⟩
  choose d hd hu using hs
  have hlim := hi.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hlim
  exact ⟨d,hd,tendsto_const_nhds.squeeze hlim
    (fun n => hpos n _ (hd n)) (fun n => (hu n).le)⟩

private def totalError (e : Exterior) (t ρ A x : ℝ) : ℝ :=
  dist x 1 + dist (e.A x) A + e.flight t ρ x + t / e.g x

private theorem small_error (ht : ∀ n, 0 < t n)
    (hr : ∀ k, 1 < r k) (hr' : Tendsto r atTop (𝓝 1))
    (hρr : ∀ k, ∀ᶠ n in atTop, r k ≤ ρ n)
    (ha : ∀ k, Tendsto (fun n => (e n).A (r k)) atTop (𝓝 (a k)))
    (hA : Tendsto a atTop (𝓝 A))
    (hz : ∀ k, Tendsto (fun n => (e n).flight (t n) (ρ n) (r k)) atTop (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ x ∈ Ioc 1 (ρ n), totalError (e n) (t n) (ρ n) A x < ε := by
  obtain ⟨k,hk,hk'⟩ := ((hr'.eventually_lt_const (show 1 < 1 + ε/4 by linarith)).and
    (hA.eventually_lt_const (show A < A + ε/4 by linarith))).exists
  obtain ⟨j,hj,hj'⟩ := ((hr'.eventually_lt_const (hr k)).and
    (hA.eventually_const_lt (show A - ε/4 < A by linarith))).exists
  have h₀ : 0 < ε/4 * (r k - r j) := mul_pos (by positivity) (sub_pos.mpr hj)
  filter_upwards [hρr k, (ha k).eventually_lt_const hk', (ha j).eventually_const_lt hj',
    (hz j).eventually_lt_const h₀, (hz j).eventually_lt_const (show 0 < ε/4 by positivity)]
    with n hb h₁ h₂ h₃ h₄
  obtain ⟨x,hx,hu,hv⟩ := (e n).flight_mean (ht n) (hr j) hj hb
  have hp := (hr j).trans hx.1
  refine ⟨x, ⟨hp,hx.2.le.trans hb⟩,?_⟩
  have hm := (e n).lapse_mono
  have h₅ := hm (mem_Ici.mpr (hr j).le) (mem_Ici.mpr hp.le) hx.1.le
  have h₆ := hm (mem_Ici.mpr hp.le) (mem_Ici.mpr (hr k).le) hx.2.le
  have ha' : dist ((e n).A x) A < ε/4 := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [h₁,h₂,h₅,h₆]
  have hx' : dist x 1 < ε/4 := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hp)]
    linarith only [hx.2,hk]
  have h₇ := hv.trans_lt ((div_lt_iff₀ (sub_pos.mpr hj)).mpr h₃)
  unfold totalError
  linarith only [hu,h₄,ha',hx',h₇]

/-- The selected fixed radii need only tend to one from above. They
need not be monotone, and the outer wall may depend on the index. -/
theorem exists_match_flight (hτ : ∀ n, (e n).τ = 4*π*t n) (hρ : ∀ n, 1 < ρ n)
    (hr : ∀ k, 1 < r k) (hr' : Tendsto r atTop (𝓝 1))
    (hρr : ∀ k, ∀ᶠ n in atTop, r k ≤ ρ n)
    (ha : ∀ k, Tendsto (fun n => (e n).A (r k)) atTop (𝓝 (a k)))
    (hA : Tendsto a atTop (𝓝 A))
    (hz : ∀ k, Tendsto (fun n => (e n).flight (t n) (ρ n) (r k)) atTop (𝓝 0)) :
    ∃ d R, Match e t d R A ∧ Flight e t d ρ := by
  have ht (n : ℕ) : 0 < t n := by
    have hu := (e n).temperature.1
    rw [hτ n] at hu
    exact pos_of_mul_pos_right hu (by positivity)
  have hpos (n : ℕ) (x : ℝ) (hx : x ∈ Ioc 1 (ρ n)) :
      0 ≤ totalError (e n) (t n) (ρ n) A x := by
    have hp := (e n).flight_nonneg (ht n) hx.1 hx.2
    have hv := div_pos (ht n) ((e n).speed_bounds hx.1).1
    unfold totalError
    positivity
  obtain ⟨d,hd,hu⟩ := select_zero (fun n => show (Ioc 1 (ρ n)).Nonempty from ⟨ρ n,hρ n,le_rfl⟩) hpos
    (small_error ht hr hr' hρr ha hA hz)
  have hf (n : ℕ) := (e n).flight_nonneg (ht n) (hd n).1 (hd n).2
  have hv (n : ℕ) := div_pos (ht n) ((e n).speed_bounds (hd n).1).1
  have hi (n : ℕ) := dist_nonneg (x := d n) (y := 1)
  have hj (n : ℕ) := dist_nonneg (x := (e n).A (d n)) (y := A)
  unfold totalError at hu
  have hd' : Tendsto d atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_const_nhds.squeeze hu hi (fun n => by linarith only [hf n,hv n,hj n])
  have ha' : Tendsto (fun n => (e n).A (d n)) atTop (𝓝 A) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_const_nhds.squeeze hu hj (fun n => by linarith only [hf n,hv n,hi n])
  have hz' : Tendsto (fun n => (e n).flight (t n) (ρ n) (d n)) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze hu hf (fun n => by linarith only [hi n,hj n,hv n])
  have hw : Tendsto (fun n => t n / (e n).g (d n)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_const_nhds.squeeze hu (fun n => (hv n).le)
      (fun n => by linarith only [hi n,hj n,hf n]), Eventually.of_forall hv⟩
  have hw' : Tendsto (fun n => (e n).g (d n) / t n) atTop atTop := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hw
  choose R hR using fun n => (e n).exists_inward (ht n) (hd n).1
  exact ⟨d,R,⟨hτ,hR,hd',ha',hw'⟩, Flight.of_integral ht hd hz'⟩

/-- Compactness on a countable family of fixed radii supplies the lapse
limits when no such limits have been selected in advance. -/
theorem exists_subseq_match_flight_of_radii
    (hτ : ∀ n, (e n).τ = 4*π*t n)
    (hr : ∀ k, 1 < r k) (hr' : Tendsto r atTop (𝓝 1))
    (hρr : ∀ k, ∀ᶠ n in atTop, r k ≤ ρ n)
    (hz : ∀ k, Tendsto (fun n => (e n).flight (t n) (ρ n) (r k)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (A : ℝ) (d : ℕ → ℝ) (R : ℕ → ℝ → ℝ), StrictMono φ ∧ A ∈ Icc (0:ℝ) 1 ∧
      Match (e ∘ φ) (t ∘ φ) d R A ∧ Flight (e ∘ φ) (t ∘ φ) d (ρ ∘ φ) := by
  let L : ℕ → ℕ → ℝ := fun n k => (e n).A (r k)
  have hc : ∀ n, L n ∈ Icc (0 : ℕ → ℝ) 1 := fun n =>
    ⟨fun k => ((e n).A_pos (hr k).le).le, fun k => (e n).lapse_le_one (hr k).le⟩
  obtain ⟨a,ha,σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq hc
  obtain ⟨A,hA,ψ,hψ,hconv⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ k, a k ∈ Icc (0:ℝ) 1 from fun k => ⟨ha.1 k,ha.2 k⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hσ.tendsto_atTop.eventually (hρr 0))
  let φ := fun n => σ (n+N)
  have hφ : StrictMono φ := fun _ _ h => hσ (Nat.add_lt_add_right h _)
  have hρ (n : ℕ) : 1 < (ρ ∘ φ) n := (hr 0).trans_le (hN _ (Nat.le_add_left _ _))
  have hl (k : ℕ) : Tendsto (fun n => (e (φ n)).A (r (ψ k))) atTop (𝓝 (a (ψ k))) :=
    (tendsto_pi_nhds.mp hlim (ψ k)).comp (tendsto_add_atTop_nat N)
  obtain ⟨d,R,hm,hf⟩ := exists_match_flight (e := e ∘ φ) (t := t ∘ φ) (r := r ∘ ψ)
    (a := a ∘ ψ) (fun n => hτ (φ n)) hρ (fun k => hr (ψ k)) (hr'.comp hψ.tendsto_atTop)
    (fun k => hφ.tendsto_atTop.eventually (hρr (ψ k))) hl hconv
    (fun k => (hz (ψ k)).comp hφ.tendsto_atTop)
  exact ⟨φ,A,d,R,hφ,hA,hm,hf⟩

/-- Only vanishing flight on fixed radii in some punctured neighborhood
of one is required. The wall is allowed to be stationary or to recede. -/
theorem exists_subseq_match_flight {B : ℝ} (hτ : ∀ n, (e n).τ = 4*π*t n)
    (hB : 1 < B) (hρ : ∀ᶠ n in atTop, B ≤ ρ n)
    (hz : ∀ x ∈ Ioo 1 B, Tendsto (fun n => (e n).flight (t n) (ρ n) x) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (A : ℝ) (d : ℕ → ℝ) (R : ℕ → ℝ → ℝ), StrictMono φ ∧ A ∈ Icc (0:ℝ) 1 ∧
      Match (e ∘ φ) (t ∘ φ) d R A ∧ Flight (e ∘ φ) (t ∘ φ) d (ρ ∘ φ) := by
  let r := fun k : ℕ => 1 + ((B-1)/2) * (1/(k+1:ℝ))
  have hr (k : ℕ) : r k ∈ Ioo 1 B := by
    have hu : 0 < (B-1)/2 := by linarith
    have hv : 1/(k+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨lt_add_of_pos_right _ (mul_pos hu (by positivity)), by
      unfold r
      linarith only [hu,mul_le_of_le_one_right hu.le hv]⟩
  have hr' : Tendsto r atTop (𝓝 1) := by
    simpa [r] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((B-1)/2)).const_add 1
  exact exists_subseq_match_flight_of_radii hτ (fun k => (hr k).1) hr'
    (fun k => hρ.mono fun _ h => (hr k).2.le.trans h) (fun k => hz _ (hr k))

end Throat
end HawkingRadiation
