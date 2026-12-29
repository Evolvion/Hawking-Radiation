import HawkingRadiation.PrecisionThermalTails
import HawkingRadiation.FiniteThermal

/-! # From difference inequalities to rigorous thermal tail intervals -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Finite.Precision

def initial (f : ℝ → ℝ) (N : ℕ) := ∑ j ∈ Finset.range N, f ((j:ℝ)+1)

theorem tail_interval {f L U : ℝ → ℝ} {a : ℝ} {N : ℕ}
    (hs : HasSum (fun j : ℕ => f ((j:ℝ)+1)) a)
    (hl : Tendsto L atTop (𝓝 0)) (hu : Tendsto U atTop (𝓝 0))
    (hd : ∀ x : ℝ, (N:ℝ)+1 ≤ x →
      L x ≤ f x + L (x+1) ∧ f x + U (x+1) ≤ U x) :
    a ∈ Icc (initial f N + L (N+1)) (initial f N + U (N+1)) := by
  have he (j : ℕ) :
      initial f N + L ((N:ℝ)+1) ≤ initial f (j+N) + L (↑(j+N)+1) ∧
      initial f (j+N) + U (↑(j+N)+1) ≤ initial f N + U ((N:ℝ)+1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := hd (↑(j+N)+1) (by gcongr; omega)
      have hp : initial f ((j+N)+1) = initial f (j+N)+f (↑(j+N)+1) :=
        Finset.sum_range_succ _ _
      rw [show j.succ+N = (j+N)+1 by omega,hp,Nat.cast_succ]
      exact ⟨ih.1.trans (by linarith only [hh.1]),le_trans (by linarith only [hh.2]) ih.2⟩
  have ht : Tendsto (fun j : ℕ => initial f (j+N)) atTop (𝓝 a) :=
    hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  have hc : Tendsto (fun j : ℕ => (↑(j+N):ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
  have h₁ := ht.add (hl.comp hc)
  have h₂ := ht.add (hu.comp hc)
  rw [add_zero] at h₁ h₂
  exact ⟨ge_of_tendsto' h₁ (fun j => (he j).1),le_of_tendsto' h₂ (fun j => (he j).2)⟩

lemma ratio_limit {j : ℕ} (hj : 0 < j) (c d : ℝ) (hd : 0 < d) :
    Tendsto (fun x : ℝ => c/(d*x^j)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hj.ne').const_mul_atTop hd)

lemma log_limit {j : ℕ} (hj : 1 < j) :
    Tendsto (fun x : ℝ => log x/x^j) atTop (𝓝 0) := by
  have hh := ratio_limit (show 0 < j-1 by omega) 1 1 zero_lt_one
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx using
      div_nonneg (log_nonneg hx) (pow_nonneg (zero_le_one.trans hx) j)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  refine (div_le_div_of_nonneg_right (log_le_self hx.le) (by positivity : 0 ≤ x^j)).trans_eq ?_
  rw [one_mul,show x^j = x^(j-1)*x by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  field_simp

def five (x : ℝ) := 1/x^5
def six (x : ℝ) := log x/x^6

theorem five_series : zetaFive ∈
    Icc (initial five 63 + fiveLo 64) (initial five 63 + fiveHi 64) := by
  have hs : HasSum (fun j : ℕ => five ((j:ℝ)+1)) zetaFive := by
    have hu : HasSum (fun j : ℕ => 1/(j:ℝ)^5) zetaFive :=
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)).hasSum
    simpa [five] using (hasSum_nat_add_iff' 1).2 hu
  have hl : Tendsto fiveLo atTop (𝓝 0) := by
    have hh := (((ratio_limit (by decide : 0 < 4) 1 4 (by norm_num)).add
      (ratio_limit (by decide : 0 < 5) 1 2 (by norm_num))).add
      (ratio_limit (by decide : 0 < 6) 5 12 (by norm_num))).sub
      (ratio_limit (by decide : 0 < 8) 7 24 (by norm_num))
    rw [add_zero,add_zero,sub_zero] at hh
    exact hh
  have hu : Tendsto fiveHi atTop (𝓝 0) := by
    have hh := hl.add (ratio_limit (by decide : 0 < 10) 1 2 (by norm_num))
    rw [add_zero] at hh
    exact hh
  have hh := tail_interval (N:=63) hs hl hu (fun x hx => five_step (by linarith))
  norm_num only [Nat.cast_ofNat,show (63:ℝ)+1=64 by norm_num] at hh
  exact hh

theorem six_series : -zetaSixPrime ∈
    Icc (initial six 159 + sixLo 160 (log 160)) (initial six 159 + sixHi 160 (log 160)) := by
  have hs : HasSum (fun j : ℕ => six ((j:ℝ)+1)) (-zetaSixPrime) := by
    rw [zetaSixPrime,neg_neg]
    apply Summable.hasSum
    have hh : Summable (fun j : ℕ => 1/((j:ℝ)+1)^5) := by
      simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5))
    refine Summable.of_nonneg_of_le (fun j => div_nonneg (log_nonneg (by simp))
      (by positivity)) (fun j => ?_) hh
    have h := log_le_self (by positivity : 0 ≤ (j:ℝ)+1)
    unfold six
    field_simp
    linarith
  have hl : Tendsto (fun x => sixLo x (log x)) atTop (𝓝 0) := by
    have hh := (((log_limit (by decide : 1 < 5)).div_const 5).add
      (ratio_limit (by decide : 0 < 5) 1 25 (by norm_num))).add
      ((log_limit (by decide : 1 < 6)).div_const 2)
    rw [zero_div,zero_div,add_zero,add_zero] at hh
    exact hh.congr fun x => by unfold sixLo; ring
  have hu : Tendsto (fun x => sixHi x (log x)) atTop (𝓝 0) := by
    have hh := hl.add (((log_limit (by decide : 1 < 7)).div_const 2).sub
      (ratio_limit (by decide : 0 < 7) 1 12 (by norm_num)))
    rw [zero_div,sub_zero,add_zero] at hh
    exact hh.congr fun x => by unfold sixHi; ring
  have hh := tail_interval (N:=159) hs hl hu (fun x hx => six_step (by norm_num at hx; linarith))
  norm_num only [Nat.cast_ofNat,show (159:ℝ)+1=160 by norm_num] at hh
  exact hh

end HawkingRadiation.Finite.Precision
