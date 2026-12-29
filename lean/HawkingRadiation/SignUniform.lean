import HawkingRadiation.WaveCertStart
import HawkingRadiation.WaveCertFarError

/-! # A single phase on the entire free-end interval -/

open Filter Set
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

/-- Compactness of the unit circle lets a comparison phase chosen at a
small positive cut go to a single limiting phase, common to all radii. -/
theorem uniform_phase {X V : ℝ → Vec} {E : ℝ → ℝ}
    (h₀ : ∀ δ : ℝ, 0 < δ → ∀ᶠ u in 𝓝[>] (0:ℝ), Close (X u) (V u) δ)
    (h : ∀ v ∈ Ioc (0:ℝ) 1, ∀ u ∈ Ioc (0:ℝ) v, ∀ z : ℂ,
      N (z • X v - V v) ≤ E v + 2*N (z • X u - V u)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v ∈ Ioc (0:ℝ) 1, N (z • X v - V v) ≤ E v := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ∃ u, u ∈ Ioo (0:ℝ) (d n) ∧ Close (X u) (V u) (d n) := by
    have hn : 0 < d n := by unfold d; positivity
    exact (Eventually.and (Ioo_mem_nhdsGT hn) (h₀ _ hn)).exists
  unfold Close at he
  choose u hu z hz hd using he
  obtain ⟨c,hc,φ,hφ,hz'⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (x := z) (fun n => by simpa [Metric.mem_sphere] using hz n)
  refine ⟨c,by simpa [Metric.mem_sphere] using hc,?_⟩
  intro v hv
  have hlim := ht.comp hφ.tendsto_atTop
  have hL : Tendsto (fun n => N (z (φ n) • X v - V v)) atTop (𝓝 (N (c • X v - V v))) :=
    N_continuous.continuousAt.tendsto.comp ((hz'.smul_const (X v)).sub_const (V v))
  have hR := (hlim.const_mul 2).const_add (E v)
  rw [mul_zero,add_zero] at hR
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [hlim.eventually_lt_const hv.1] with n hn
  exact (h v hv (u (φ n)) ⟨(hu _).1,((hu _).2.trans hn).le⟩ _).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hd _) (by norm_num)) _)

variable {g : ℝ → ℝ} {β n a τ k t R α γ ε : ℝ} {Q P : Solution g k (Ioi t)}

theorem CoreTrial.close_uniform {V : ℝ → Vec} (h : CoreTrial (t*k/τ) n a τ V ε)
    (hi : Incoming Q) (ht : 0 < t) (hn : 0 < n) (ha : 0 < a) (hτ : 0 < τ)
    (hg : ∀ v ∈ Ioc (0:ℝ) 1, g (t*(1+v/n)) = coreSpeed n a τ v) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v ∈ Ioc (0:ℝ) 1,
      N (z • exactCore Q (t*k/τ) n v - V v) ≤ ε*v := by
  have hc : Tendsto V (𝓝[>] (0:ℝ)) (𝓝 (free (-1))) := by
    rw [← h.start]
    exact (h.cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  apply uniform_phase (fun _ => close_limit (fun _ => exactCore_close hi ht hn (t*k/τ)) hc)
  intro v hv u hu z
  have he := core_error (fun x hx => exactCore_deriv Q ht hn ha hτ hx.1 (hg x hx))
    h.cont h.residual hn hu.1 hu.2 hv.2 z
  refine he.trans ?_
  linarith only [mul_nonneg h.nonneg hu.1.le, N_nonneg (z • exactCore Q (t*k/τ) n u - V u)]

theorem FarTrial.close_uniform {m : ℝ → ℂ} (h : FarTrial (t*k*R) α γ m ε)
    (ho : Outgoing P) (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (hR : 1 < R)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, |x*farG α γ x/(t*k*R)| ≤ 1/2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v ∈ Ioc (0:ℝ) 1,
      N (z • exactFar P R v - farTrialState (t*k*R) α γ v m) ≤ 2*(ε/(t*k*R)*v) := by
  have hc : Tendsto (fun u => farTrialState (t*k*R) α γ u m) (𝓝[>] (0:ℝ)) (𝓝 (free 1)) := by
    have h₀ : farTrialState (t*k*R) α γ 0 m = free 1 := by simp [farTrialState,free,h.start]
    rw [← h₀]
    exact (farTrial_continuous h.diff h.diff' (t*k*R) α γ).continuousWithinAt
  apply uniform_phase (fun _ => close_limit (fun _ => exactFar_close ho ht hR) hc)
  intro v hv u hu z
  exact (h.error P hg ht hk hR hf hp hu.1 hu.2 hv.2 z).trans_eq (by ring)

end HawkingRadiation.WaveCert
