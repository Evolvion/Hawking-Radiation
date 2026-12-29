import HawkingRadiation.PackCharged
import HawkingRadiation.WaveCertTail

/-! # Rational bins and independently rounded tail parameters -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

/-- The nominal geometry is rational. The exact geometry is allowed
to lie in the separately certified profile enclosure. -/
def tailData (f : Bin) (R μ ν : ℚ) (dμ dν : ℚ := 0) : TailData :=
  ⟨⟨fixed (f.center * R),fixed (f.delta * R)⟩,fixed (μ/R),fixed (ν/R^2),
   fixed (dμ/R),fixed (dν/R^2)⟩

theorem dyad_error (w : ℚ) : |(w:ℝ)-dyad (fixed w)| ≤ 1/10^32 := by
  rw [abs_sub_comm,dyad,div_sub' unit_pos.ne',abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  exact (fixed_err w).trans (by norm_num [unit])

theorem ratio_error {m : ℝ} {M R : ℚ} (hm : |m-M| ≤ 1/10^30) (hr : 1 ≤ (R:ℝ)) :
    |m/(R:ℝ)-dyad (fixed (M/R))| ≤ tol := by
  have hh : |m/(R:ℝ)-(↑(M/R):ℝ)| ≤ 1/10^30 := by
    have hp := zero_lt_one.trans_le hr
    rw [Rat.cast_div,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hm.trans (le_mul_of_one_le_right (by norm_num) hr)
  exact (abs_sub_le _ (↑(M/R):ℝ) _).trans ((add_le_add hh (dyad_error _)).trans (by norm_num [tol]))

variable {x : ℝ} {f : Bin} {R M N A B : ℚ} {μ ν a b : ℝ}

theorem tail_accurate (hx : |x| ≤ 1) (hr : 1 ≤ (R:ℝ))
    (hμ : |μ-M| ≤ 1/10^30) (hν : |ν-N| ≤ 1/10^30)
    (ha : |a-A| ≤ 1/10^30) (hb : |b-B| ≤ 1/10^30) :
    (tailData f R M N A B).Accurate x (f.freq x * R) (μ/R) (ν/(R:ℝ)^2) (a/R) (b/(R:ℝ)^2) := by
  have hr' : 1 ≤ (↑(R^2):ℝ) := by rw [Rat.cast_pow]; exact one_le_pow₀ hr
  refine ⟨?_,ratio_error hμ hr,?_,ratio_error ha hr,?_⟩
  · have h₁ := dyad_error (f.center*R)
    have h₂ := dyad_error (f.delta*R)
    have h₃ := mul_le_mul hx h₂ (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at h₃
    refine le_trans ?_ (((abs_add_le ..).trans (add_le_add h₁ h₃)).trans (by norm_num [tol]))
    apply le_of_eq
    congr 1
    simp only [tailData,Band.real,Bin.freq,Rat.cast_mul]
    ring
  · simpa only [Rat.cast_pow,tailData] using ratio_error hν hr'
  · simpa only [Rat.cast_pow,tailData] using ratio_error hb hr'

theorem tail_accurate_basic (hx : |x| ≤ 1) (hr : 1 ≤ (R:ℝ))
    (hμ : |μ-M| ≤ 1/10^30) (hν : |ν-N| ≤ 1/10^30) :
    (tailData f R M N).Accurate x (f.freq x * R) (μ/R) (ν/(R:ℝ)^2) 0 0 := by
  simpa only [zero_div] using tail_accurate (f := f) (A := 0) (B := 0) (a := 0) (b := 0)
    hx hr hμ hν (by norm_num) (by norm_num)


theorem outgoing_tail {g : ℝ → ℝ} {k t : ℝ} {P : Solution g k (Ioi t)} {n m : ℕ}
    (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hR : 1 < (R:ℝ))
    (hμ : |μ-M| ≤ 1/10^30) (hν : |ν-N| ≤ 1/10^30)
    (hc : (tailData f R M N).test n m) (hw : t*k = f.freq x)
    (ho : Outgoing P) (hg : Speed g t) (ht : 0 < t) (hk : 0 < k)
    (hf : ∀ r : ℝ, (R:ℝ) ≤ r → g (t*r) = 1-μ/r+ν/r^2)
    (ha : |μ| ≤ (R:ℝ)) (hb : |ν| ≤ (R:ℝ)^2) (hz : 32 ≤ f.freq x * R) :
    ∃ w, ((tailData f R M N).result n m).Valid n x w ∧ Close (row P R) w (1/10^14) := by
  have hd := tail_accurate_basic (f := f) hx hR.le hμ hν
  rw [← hw] at hd hz
  have hr := zero_lt_one.trans hR
  apply TailData.row_close hn₀ hn hx hd hc ho hg ht hk hR _ _ _ hz
  · intro y hy
    rw [hf _ (le_div_iff₀ hy.1 |>.mpr (mul_le_of_le_one_right hr.le hy.2)),farF]
    have := hy.1
    field_simp
  · rwa [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
  · rwa [abs_div,abs_of_pos (sq_pos_of_pos hr),div_le_iff₀ (sq_pos_of_pos hr),one_mul]

end HawkingRadiation.WaveCert
