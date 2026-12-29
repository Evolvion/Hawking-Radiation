import HawkingRadiation.Thermodynamics

/-! # Truncated Planck tail moments with a relative error bound -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Quartile

/-- Tail of a single exponential times the jth power. -/
def term (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => exp (-(a*x))/a
  | j+1, x => (x^(j+1)*exp (-(a*x))+(j+1:ℝ)*term a j x)/a

def approx (j n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, term (i+1) (j+3) x

def tail (j : ℕ) (x : ℝ) := ∫ k in Ioi x, k^j*p k

variable {a x k : ℝ}

lemma term_deriv (ha : 0 < a) (j : ℕ) (x : ℝ) :
    HasDerivAt (term a j) (-(x^j*exp (-(a*x)))) x := by
  have hd := ((hasDerivAt_id' x).const_mul a).neg.exp
  simp only [Pi.neg_apply] at hd
  induction j with
  | zero =>
    simp only [term,pow_zero,one_mul]
    exact (hd.div_const a).congr_deriv (by field_simp)
  | succ j ih =>
    refine ((((hasDerivAt_id' x).fun_pow (j+1)).fun_mul hd).fun_add
      (ih.const_mul (j+1:ℝ))).div_const a |>.congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
    ring

lemma term_limit (ha : 1 ≤ a) (j : ℕ) :
    Tendsto (term a j) atTop (𝓝 0) := by
  have ht (n : ℕ) : Tendsto (fun x => x^n*exp (-(a*x))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using by positivity
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    gcongr
    exact le_mul_of_one_le_left hx.le ha
  induction j with
  | zero =>
    simpa only [term,pow_zero,one_mul,zero_div] using (ht 0).div_const a
  | succ j ih =>
    simpa only [term,mul_zero,add_zero,zero_div] using
      ((ht (j+1)).add (ih.const_mul (j+1:ℝ))).div_const a

lemma approx_deriv (hx : 0 < x) (j n : ℕ) :
    HasDerivAt (approx j n) (-(x^j*p x*(1-exp (-x)^n))) x := by
  induction n with
  | zero => unfold approx; simpa using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    rw [show approx j (n+1) = fun r => approx j n r + term (n+1) (j+3) r from
      funext fun _ => Finset.sum_range_succ _ _]
    refine (ih.fun_add (term_deriv (by positivity) _ _)).congr_deriv ?_
    rw [show exp (-(((n:ℝ)+1)*x)) = exp (-x)^n * exp (-x) by
      rw [← exp_nat_mul,← exp_add]; congr 1; ring,pow_succ (exp (-x))]
    have hp : p x*(1-exp (-x)) = x^3*exp (-x) := by
      have hh := exp_sub_one_pos hx
      rw [p,exp_neg]
      field_simp
    linear_combination x^j * exp (-x)^n * hp

lemma approx_limit (j n : ℕ) : Tendsto (approx j n) atTop (𝓝 0) := by
  induction n with
  | zero => unfold approx; simp
  | succ n ih =>
    rw [show approx j (n+1) = fun r => approx j n r + term (n+1) (j+3) r from
      funext fun _ => Finset.sum_range_succ _ _]
    simpa only [add_zero] using ih.add (term_limit (by simp : 1 ≤ (n:ℝ)+1) (j+3))

lemma decay_seven (hx : 2 ≤ x) : exp (-x) ≤ 1/7 := by
  have he := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (he.trans (exp_le_exp.mpr hx))

theorem approx_bound (hx : 2 ≤ x) (j : ℕ) :
    approx j 32 x ≤ tail j x ∧ tail j x ≤ approx j 32 x*10^24/(10^24-1) := by
  let f (k : ℝ) := k^j*p k
  let g (k : ℝ) := f k*(1-exp (-k)^32)
  let c : ℝ := (10^24-1)/10^24
  have hx' : 0 < x := by linarith
  have hi : IntegrableOn f (Ioi x) := (integrable_moment j).mono_set (Ioi_subset_Ioi hx'.le)
  have he (k : ℝ) (hk : k ∈ Ioi x) : 0 ≤ g k ∧ c*f k ≤ g k ∧ g k ≤ f k := by
    have hu := pow_le_pow_left₀ (exp_pos _).le (decay_seven (hx.trans (mem_Ioi.mp hk).le)) 32
    have hh : c ≤ 1-exp (-k)^32 := by unfold c; linarith
    have hp := hx'.trans hk
    have hf : 0 ≤ f k := mul_nonneg (pow_nonneg hp.le j) (p_pos hp).le
    rw [show g k = (1-exp (-k)^32)*f k by unfold g; ring]
    exact ⟨mul_nonneg (le_trans (by unfold c; norm_num) hh) hf,
      mul_le_mul_of_nonneg_right hh hf,mul_le_of_le_one_left hf (sub_le_self _ (by positivity))⟩
  have hg : IntegrableOn g (Ioi x) := by
    have hp := continuous_p
    refine hi.mono' (show Continuous g by unfold g f; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_of_nonneg (he k hk).1]
    exact (he k hk).2.2
  have hz : (∫ k in Ioi x, g k) = approx j 32 x := by
    have hd (k : ℝ) (hk : k ∈ Ici x) :
        HasDerivAt (fun r => -approx j 32 r) (g k) k := by
      exact (approx_deriv (hx'.trans_le hk) j 32).neg.congr_deriv (neg_neg _)
    have hh := integral_Ioi_of_hasDerivAt_of_tendsto
      (hd x (mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
      (fun r hr => hd r (mem_Ioi.mp hr).le) hg (approx_limit j 32).neg
    simpa using hh
  have hu := setIntegral_mono_on (hi.const_mul c) hg measurableSet_Ioi (fun k hk => (he k hk).2.1)
  rw [integral_const_mul,hz] at hu
  rw [← hz]
  refine ⟨setIntegral_mono_on hg hi measurableSet_Ioi (fun k hk => (he k hk).2.2),?_⟩
  rw [hz,le_div_iff₀ (by norm_num)]
  change (∫ k in Ioi x, f k) * _ ≤ _
  unfold c at hu
  linarith

end HawkingRadiation.Spectrum.Quartile
