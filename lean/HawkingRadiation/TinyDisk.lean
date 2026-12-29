import HawkingRadiation.TinyControl

/-! # Reduction of order at the selected tiny wall

The weighted optical length from the wall is bounded by the largest
dyadic optical length times a geometric series. The real wall disk
then bounds both the wall density and the replacement error.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {a b k t K L δ : ℝ} {d J : ℕ} {w : Wave g k (Ioi t)}
  {P Q : Solution g k (Ioi t)}

private theorem wall_piece (hg : Speed g t) (ha : t < a) (hk : 0 < k)
    (hu : ∀ r ∈ Icc (2*a) (4*a), 1/2 ≤ w.u r) :
    θ w (2*a) (4*a) ∈ Icc 0 (4*k*Transfer.length g a) := by
  have ha₀ := hg.radius_pos ha
  have ht : t < 2*a := by linarith
  have hl : 2*a ≤ 4*a := by linarith
  have h₁ := (Reflecting.kernel_continuous hg ht
    (fun r hr => (by norm_num : (0:ℝ) < 1/2).trans_le (hu r hr))).intervalIntegrable_of_Icc hl
      (μ := volume)
  have hc : ContinuousOn (fun r => 1/g r) (Icc (2*a) (4*a)) := by
    intro r hr
    exact (continuousAt_const.div (hg.diff (ht.trans_le hr.1)).continuousAt
      (hg.pos (ht.trans_le hr.1)).ne').continuousWithinAt
  have h₂ := (hc.intervalIntegrable_of_Icc hl (μ := volume)).const_mul (4*k)
  rw [θ,Transfer.length,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_nonneg hl
    intro r hr
    have hp := hg.pos (ht.trans_le hr.1)
    unfold kernel; positivity
  apply intervalIntegral.integral_mono_on hl (h₁.const_mul _) h₂
  intro r hr
  have hp := hg.pos (ht.trans_le hr.1)
  have hv := hu r hr
  have hv' : 0 < w.u r := by linarith
  have hr' : 0 < r := hg.radius_pos (ht.trans_le hr.1)
  have hs : (2*a)^2 ≤ r^2 := pow_le_pow_left₀ (by positivity) hr.1 2
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 1/2) hv 2) (sq_nonneg r)
  unfold kernel
  field_simp
  nlinarith only [hs,hu']

theorem tiny_angle (hg : Speed g t) (ha : t < start J) (hk : 0 < k)
    (hj : d ≤ J) (hu : ∀ r ∈ Icc (dyad J) (dyad d), 1/2 ≤ w.u r)
    (hδ : 0 < δ) (hs : innerSquares g d J ≤ δ^2) :
    θ w (dyad J) (dyad d) ∈ Icc 0 (8*k*δ) := by
  induction J, hj using Nat.le_induction with
  | base =>
    simp only [θ,intervalIntegral.integral_same,mul_zero]
    exact ⟨le_rfl,by positivity⟩
  | succ j hj ih =>
    have h₁ := dyad_anti (Nat.le_succ j)
    have h₂ := dyad_anti hj
    have hd : 2*start (j+1) = dyad (j+1) := dyad_double _
    have hd' : 4*start (j+1) = dyad j := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc,hd,dyad_double]
    rw [innerSquares_step g hj] at hs
    have hi := ih (ha.trans_le (dyad_anti (Nat.le_succ _)))
      (fun r hr => hu r ⟨h₁.trans hr.1,hr.2⟩) (by linarith [sq_nonneg (Transfer.length g
        (start (j+1)))])
    have hv (r : ℝ) (hr : r ∈ Icc (2*start (j+1)) (4*start (j+1))) : 1/2 ≤ w.u r := by
      rw [hd,hd'] at hr
      exact hu r ⟨hr.1,hr.2.trans h₂⟩
    have hp := wall_piece hg ha hk hv
    rw [hd,hd'] at hp
    have ht := ha.trans_le (dyad_anti (Nat.le_succ (j+1)))
    have hc := Reflecting.kernel_continuous hg ht
      (fun r hr => (by norm_num : (0:ℝ) < 1/2).trans_le (hu r hr))
    have ha' := (hc.mono (Icc_subset_Icc le_rfl h₂)).intervalIntegrable_of_Icc h₁ (μ := volume)
    have hb' := (hc.mono (Icc_subset_Icc h₁ le_rfl)).intervalIntegrable_of_Icc h₂ (μ := volume)
    have he : θ w (dyad (j+1)) (dyad d) =
        θ w (dyad (j+1)) (dyad j) + θ w (dyad j) (dyad d)/4 := by
      unfold θ
      rw [← intervalIntegral.integral_add_adjacent_intervals ha' hb']
      rw [dyad_start,start_half]; ring
    have hl : Transfer.length g (start (j+1)) ≤ δ := by
      nlinarith only [hs,hδ,innerSquares_nonneg g d j]
    rw [he]
    have hlk := mul_le_mul_of_nonneg_left hl hk.le
    exact ⟨by linarith only [hp.1,hi.1], by linarith only [hp.2,hi.2,hlk,mul_pos hk hδ]⟩


def tinyDiskBound (L b : ℝ) := exp (3/b/L) / (L*b*(1/2))^2

theorem tinyDiskBound_pos (hL : 0 < L) (hb : 0 < b) : 0 < tinyDiskBound L b := by
  unfold tinyDiskBound; positivity

theorem Reflecting.tiny_floor (hw : Reflecting w (dyad J)) (hg : Speed g t)
    (ha : t < start J) (hk : 0 < k) (hle : k ≤ K) (hj : d ≤ J)
    (hs : 8*K^2*innerSquares g d J ≤ 1/2) :
    ∀ x ∈ Icc (dyad J) (dyad d), 1/2 ≤ w.u x := by
  intro x hx
  linarith only [(abs_le.mp (hw.tiny_field hg ha hk hle hj hx)).1,hs]

theorem Outgoing.tiny_disk (ho : Outgoing P) (hw : Reflecting w (dyad J)) (hg : Speed g t)
    (ha : t < start J) (hL : 0 < L) (hk : L ≤ k) (hle : k ≤ K) (hj : d ≤ J)
    (hs : 8*K^2*innerSquares g d J ≤ 1/2) :
    P.N (dyad J) ≤ tinyDiskBound L (dyad d) ∧
    Complex.normSq (P.M (dyad J) - (θ w (dyad J) (dyad d) : ℂ)) ≤
      ((K*dyad J)^2*tinyDiskBound L (dyad d))^2 := by
  have hk' := hL.trans_le hk
  have hb := dyad_anti hj
  have hd := dyad_pos d
  have ht := ha.trans_le (dyad_anti (Nat.le_succ J))
  have hu := hw.tiny_floor hg ha hk' hle hj hs
  have hp (x : ℝ) (hx : x ∈ Icc (dyad J) (dyad d)) : 0 < w.u x :=
    lt_of_lt_of_le (by norm_num) (hu x hx)
  have he : H g k (dyad d) (w.u (dyad d)) ≤ tinyDiskBound L (dyad d) := by
    have hl := hg.tail_bound (ht.trans_le hb)
    have h₁ := (div_le_div_of_nonneg_right hl hk'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hL hk)
    have hh := hu _ (right_mem_Icc.mpr hb)
    apply div_le_div₀ (exp_pos _).le (exp_le_exp.mpr h₁) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_right hk hd.le) hh (by norm_num) (by positivity)) _
  have hn := (ho.wall_density hw hg hk' ht hb hp).trans he
  refine ⟨hn,(ho.disk hw hg hk' ht hb hp).trans ?_⟩
  have hm := ho.N_pos hg.start hk' ht
  have h₀ := pow_le_pow_left₀ (mul_pos hk' (dyad_pos J)).le
    (mul_le_mul_of_nonneg_right hle (dyad_pos J).le) 2
  rw [ho.M_im hg.start ht,sq ((K*dyad J)^2*_)]
  exact mul_le_mul (mul_le_mul h₀ he (hm.le.trans (ho.wall_density hw hg hk' ht hb hp))
    (sq_nonneg _)) (mul_le_mul h₀ hn hm.le (sq_nonneg _))
    (by positivity) (mul_nonneg (sq_nonneg _) (hm.le.trans hn))

theorem Outgoing.tiny_sigma (ho : Outgoing P) (hw : Reflecting w (dyad J)) (hg : Speed g t)
    (ha : t < start J) (hL : 0 < L) (hk : L ≤ k) (hle : k ≤ K) (hj : d ≤ J)
    (hs : 8*K^2*innerSquares g d J ≤ 1/2) :
    P.σ (dyad J) ≤ 1 + 128*K^2*innerSquares g d J +
      2*((K*dyad J)^2*tinyDiskBound L (dyad d))^2 +
      2*((K*dyad J)^2*tinyDiskBound L (dyad d)) := by
  have h₀ := hL.trans_le hk
  have ht := ha.trans_le (dyad_anti (Nat.le_succ J))
  have ha₀ := dyad_pos J
  obtain ⟨hn,hb⟩ := ho.tiny_disk hw hg ha hL hk hle hj hs
  have hu := hw.tiny_floor hg ha h₀ hle hj hs
  have hθ : θ w (dyad J) (dyad d)^2 ≤ 64*K^2*innerSquares g d J := by
    let x := innerSquares g d J
    have hx : 0 ≤ x := innerSquares_nonneg g d J
    have he : ∀ᶠ n : ℕ in atTop, θ w (dyad J) (dyad d)^2 ≤
        (8*K*(√x + 1/(n+1:ℝ)))^2 := by
      refine Eventually.of_forall fun n => ?_
      have hδ : 0 < √x + 1/(n+1:ℝ) := by positivity
      have hh := tiny_angle hg ha h₀ hj hu hδ
        ((sq_sqrt hx).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _)
          (le_add_of_nonneg_right (by positivity)) _))
      exact pow_le_pow_left₀ hh.1
        (hh.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
          (by norm_num)) hδ.le)) _
    have hl := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
      (√x)).const_mul (8*K)).pow 2
    have h := ge_of_tendsto hl he
    rw [add_zero,mul_pow, sq_sqrt hx] at h
    unfold x at h
    linarith only [h]
  have hi : (P.M (dyad J)).im ≤ (K*dyad J)^2*tinyDiskBound L (dyad d) := by
    rw [ho.M_im hg.start ht]
    exact mul_le_mul (pow_le_pow_left₀ (mul_pos h₀ ha₀).le
      (mul_le_mul_of_nonneg_right hle ha₀.le) _) hn (ho.N_pos hg.start h₀ ht).le (sq_nonneg _)
  have hr : (t/dyad J)^2 ≤ 1 := pow_le_one₀ (div_nonneg hg.start ha₀.le)
    ((div_le_one ha₀).mpr ht.le)
  have him : 0 ≤ (P.M (dyad J)).im := by
    rw [ho.M_im hg.start ht]; exact mul_nonneg (sq_nonneg _) (ho.N_pos hg.start h₀ ht).le
  have hh := mul_le_of_le_one_left him hr
  rw [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,sub_zero] at hb
  rw [Solution.σ,Complex.normSq_apply]
  nlinarith only [hθ,hb,hi,hh,sq_nonneg ((P.M (dyad J)).im),
    sq_nonneg ((P.M (dyad J)).re - 2*θ w (dyad J) (dyad d))]

end HawkingRadiation.Transfer
