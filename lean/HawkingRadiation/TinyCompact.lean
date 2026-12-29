import HawkingRadiation.TinyDisk

/-! # Uniform lower comparison on compact frequency intervals

The density is bounded at a single sufficiently small fixed dyad.
The error estimate can then use an even smaller fixed dyad depending
on the desired accuracy. No regularity of a frequency parametrization
is needed for either estimate.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.TinyWall

open Transfer

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {J : ℕ → ℕ} {K L ε : ℝ} (h : TinyWall e t J)

include h

theorem small (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ᶠ n in atTop, d ≤ J n ∧
      8*K^2*innerSquares (thermal (e n) (t n)) d (J n) ≤ ε := by
  filter_upwards [h.tail (ε/(8*K^2)) (by positivity)] with d hd
  filter_upwards [hd,h.large.eventually (eventually_ge_atTop d)] with n hn hn'
  exact ⟨hn', by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hn |>.le⟩

/-- This covers normalized imaginary-frequency left modes as well. -/
theorem field_change (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ (u v : ℝ → ℝ),
      InnerPair (thermal (e n) (t n)) K (dyad (J n)) (dyad d) u v →
      v (dyad (J n)) = 0 →
      ∀ x ∈ Icc (dyad (J n)) (dyad d), |u x - u (dyad (J n))| ≤ ε := by
  filter_upwards [h.small hK hε] with _ hd
  filter_upwards [hd] with n hn u v huv hv x hx
  have hh := huv.field_change (thermal_speed _ (h.positive n)) (h.outside n) hK.le hn.1 hx
  rw [hv,zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  exact hh.trans hn.2

theorem density_bound (hL : 0 < L) (hK : 0 < K) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ k ∈ Icc L K,
      ∀ (P : Solution (thermal (e n) (t n)) k (Ioi (t n)))
        (w : Wave (thermal (e n) (t n)) k (Ioi (t n))),
        Outgoing P → Reflecting w (dyad (J n)) → P.N (dyad (J n)) ≤ C := by
  obtain ⟨d,hd⟩ := (h.small hK (show 0 < (1:ℝ)/2 by norm_num)).exists
  refine ⟨_,tinyDiskBound_pos hL (dyad_pos d),?_⟩
  filter_upwards [hd] with n hn k hk P w ho hw
  exact (ho.tiny_disk hw (thermal_speed _ (h.positive n)) (h.outside n)
    hL hk.1 hk.2 hn.1 hn.2).1

theorem sigma_small (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k ∈ Icc L K,
      ∀ (P : Solution (thermal (e n) (t n)) k (Ioi (t n)))
        (w : Wave (thermal (e n) (t n)) k (Ioi (t n))),
        Outgoing P → Reflecting w (dyad (J n)) → P.σ (dyad (J n)) ≤ 1 + ε := by
  obtain ⟨d,hd⟩ := (h.small hK (show 0 < min (1/2) (ε/32) by positivity)).exists
  let X := fun n => (K*dyad (J n))^2*tinyDiskBound L (dyad d)
  have ht : Tendsto X atTop (𝓝 0) := by
    simpa only [X,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using
      ((h.radius.const_mul K).pow 2).mul_const (tinyDiskBound L (dyad d))
  have hs : Tendsto (fun n => 2*(X n)^2 + 2*X n) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
      ((ht.pow 2).const_mul 2).add (ht.const_mul 2)
  filter_upwards [hd,hs.eventually_lt_const (half_pos hε)] with n hn hn' k hk P w ho hw
  have h₀ := ho.tiny_sigma hw (thermal_speed _ (h.positive n)) (h.outside n)
    hL hk.1 hk.2 hn.1 (le_min_iff.mp hn.2).1
  unfold X at hn'
  linarith only [h₀,hn',(le_min_iff.mp hn.2).2]

theorem relative (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k ∈ Icc L K,
      ∀ (P Q : Solution (thermal (e n) (t n)) k (Ioi (t n)))
        (w : Wave (thermal (e n) (t n)) k (Ioi (t n))),
        Outgoing P → Incoming Q → Reflecting w (dyad (J n)) →
          P.N (dyad (J n)) ≤ (1+ε)*P.D Q (dyad (J n)) := by
  filter_upwards [h.sigma_small hL hK hε] with n hn k hk P Q w ho hi hw
  have ht := h.positive n
  have ha := h.inside n
  have hk' := hL.trans_le hk.1
  have hN := ho.N_pos ht.le hk' ha
  have hM := ho.M_im ht.le ha
  have hσ : 0 < P.σ (dyad (J n)) := by
    rw [Solution.σ,hM]
    have h₀ := Complex.normSq_nonneg (P.M (dyad (J n)))
    positivity
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp
    ((div_le_div_of_nonneg_left hN.le hσ (hn k hk P w ho hw)).trans
      (ho.wall_bound hi ht hk' ha))

/-- The lower comparison in the paper, uniform on arbitrary fixed
positive compact frequency intervals. -/
theorem compactD (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k ∈ Icc L K,
      ∀ (P Q : Solution (thermal (e n) (t n)) k (Ioi (t n)))
        (w : Wave (thermal (e n) (t n)) k (Ioi (t n))),
        Outgoing P → Incoming Q → Reflecting w (dyad (J n)) →
          P.N (dyad (J n)) - ε ≤ P.D Q (dyad (J n)) := by
  obtain ⟨C,hC,hb⟩ := h.density_bound hL hK
  filter_upwards [hb,h.relative hL hK (div_pos hε hC)] with n hn hn' k hk P Q w ho hi hw
  have hf := hn _ hk P w ho hw
  have hh := hn' _ hk P Q w ho hi hw
  rcases le_total C (P.D Q (dyad (J n))) with h₁|h₁
  · exact (sub_le_self _ hε.le).trans (hf.trans h₁)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_pos hε hC).le
  rw [div_mul_cancel₀ _ hC.ne'] at h₂
  linarith only [hh,h₂]

end HawkingRadiation.TinyWall
