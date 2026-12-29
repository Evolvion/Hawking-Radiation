import HawkingRadiation.LeadingFlat

/-!
# Signed thermal tests for a heat lower limit

For fixed m compare with a difference of two Gaussians. The first
shifts the free heat curve slightly to the right. The second makes the
test nonpositive at large heat times. On the remaining time interval
a finite grid and monotonicity suffice to turn pointwise lower limits
into an exact heat order. These tests recover the entire Planck mass.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat

variable {u v : ℝ} {D : ℕ → ℝ → ℝ} {N : ℝ → ℝ}

theorem diagonal_anti (hp : ∀ k, 0 < k → 0 ≤ N k) (hi : FinitePower N) (hu : 0 < u)
    (huv : u ≤ v) : diagonal N v ≤ diagonal N u := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2/π)
  apply setIntegral_mono_on (gaussian_integrable hi (hu.trans_le huv))
    (gaussian_integrable hi hu) measurableSet_Ioi
  intro k hk
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg huv) (sq_nonneg _)))
    (mul_nonneg (hp k hk) (sq_nonneg _))

theorem diagonal_nonneg (hp : ∀ k, 0 < k → 0 ≤ N k) (u : ℝ) : 0 ≤ diagonal N u :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ hk =>
    mul_nonneg (mul_nonneg (hp _ hk) (sq_nonneg _)) (exp_pos _).le)

theorem free_anti (hu : 0 < u) (huv : u ≤ v) : free v ≤ free u :=
  diagonal_anti (fun _ _ => zero_le_one) free_power hu huv

theorem free_pos (hu : 0 < u) : 0 < free u := by
  apply mul_pos (by positivity : 0 < 2/π)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => by exact mul_nonneg (by positivity) (exp_pos _).le)
    (gaussian_integrable free_power hu)).mpr ?_
  have h : Ioi (0:ℝ) ⊆ Function.support (fun k : ℝ => 1*k^2*exp (-u*k^2)) ∩ Ioi 0 :=
    fun k hk => ⟨(by have : 0 < k := hk; show 1*k^2*exp (-u*k^2) ≠ 0; positivity),hk⟩
  exact lt_of_lt_of_le (by simp : 0 < volume (Ioi (0:ℝ))) (measure_mono h)

theorem scale_four (u : ℝ) : free u = 8*free (4*u) := by
  let f := fun y k : ℝ => 1*k^2*exp (-y*k^2)
  have he (k : ℝ) : f u (2*k) = 4*f (4*u) k := by unfold f; ring_nf
  have hh := integral_comp_mul_left_Ioi' (f u) 0 (by norm_num : (0:ℝ) < 2)
  simp_rw [smul_eq_mul,he,integral_const_mul,mul_zero] at hh
  change (2/π)*(∫ k in Ioi 0, f u k) = 8*((2/π)*∫ k in Ioi 0, f (4*u) k)
  rw [← hh]
  ring

def shift (m : ℕ) := 1/(m+1:ℝ)

def reference (m : ℕ) (k : ℝ) := exp (-shift m*k^2) - 8*exp (-(m+1:ℝ)*k^2)

theorem shift_pos (m : ℕ) : 0 < shift m := by unfold shift; positivity

theorem reference_bound (m : ℕ) (k : ℝ) : ‖reference m k‖ ≤ 9 := by
  have h₁ := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (shift_pos m).le) (sq_nonneg k))
  have h₂ := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity : 0 ≤ (m+1:ℝ))) (sq_nonneg k))
  unfold reference
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [exp_pos (-shift m*k^2)],by linarith [exp_pos (-(m+1:ℝ)*k^2)]⟩

theorem reference_integrable (m : ℕ) : FinitePower (reference m) :=
  weight_integrable.integrable.bdd_mul (c := 9)
    (Measurable.aestronglyMeasurable (by unfold reference; fun_prop))
    (Eventually.of_forall fun k => reference_bound m k)

theorem reference_limit : Tendsto (luminosity ∘ reference) atTop (𝓝 1) := by
  have ht : Tendsto shift atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [Function.comp_def,luminosity_integral]
  rw [← weight_unit]
  apply tendsto_integral_of_dominated_convergence (fun k => 9*‖weight k‖)
    (fun m => (reference_integrable m).integrable.aestronglyMeasurable)
    (weight_integrable.integrable.norm.const_mul _) _ _
  · intro m
    exact Eventually.of_forall fun k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (reference_bound m k) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have h₀ : 0 < k := hk
  have h₁ := (ht.neg.mul_const (k^2)).rexp
  have h₂ := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const
      (sq_pos_of_pos h₀)))
  simpa only [reference,Function.comp_def,neg_zero,zero_mul,exp_zero,mul_zero,sub_zero,
    one_mul,neg_mul] using (h₁.sub (h₂.const_mul 8)).mul_const (weight k)

theorem reference_heat (m : ℕ) (hu : 0 < u) :
    diagonal (reference m) u = free (u+shift m) - 8 * free (u+((m:ℝ)+1)) := by
  let g := fun y k : ℝ => 1*k^2*exp (-y*k^2)
  have he (k : ℝ) : reference m k * k^2 * exp (-u*k^2) =
      g (u+shift m) k - 8*g (u+((m:ℝ)+1)) k := by
    unfold reference g
    simp only [neg_add,add_mul,exp_add]
    ring
  have hi : IntegrableOn (g (u+shift m)) (Ioi 0) :=
    gaussian_integrable free_power (add_pos hu (shift_pos m))
  have hj : IntegrableOn (g (u+((m:ℝ)+1))) (Ioi 0) :=
    gaussian_integrable free_power (by positivity)
  unfold Heat.diagonal
  simp_rw [he]
  rw [integral_sub hi (hj.const_mul _),integral_const_mul]
  unfold free Heat.diagonal g
  ring

theorem reference_below (m : ℕ) (hu : 0 < u) : diagonal (reference m) u ≤ free u := by
  rw [reference_heat m hu]
  exact (sub_le_self _ (mul_nonneg (by norm_num) (free_nonneg _))).trans
    (free_anti hu (le_add_of_nonneg_right (shift_pos _).le))

theorem reference_order (hp : ∀ n k, 0 < k → 0 ≤ D n k) (hi : ∀ n, FinitePower (D n))
    (hf : ∀ u, 0 < u → Lower (fun n => diagonal (D n) u) (free u)) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ u, 0 < u → diagonal (reference m) u ≤ diagonal (D n) u := by
  let M := (m:ℝ)+1
  let δ := shift m
  have hd : 0 < δ := shift_pos m
  have hm : 0 < M := by unfold M; positivity
  have hg (j : ℕ) : 0 < ((j:ℝ)+1)*δ := by positivity
  have hu (j : ℕ) : free (((j:ℝ)+1)*δ) - 8*free (M+M) < free (((j:ℝ)+1)*δ) :=
    sub_lt_self _ (mul_pos (by norm_num) (free_pos (by positivity)))
  have ht := (eventually_all_finset (Finset.range (⌊M/δ⌋₊+1))
    (p := fun j n => free (((j:ℝ)+1)*δ)-8*free (M+M) < diagonal (D n) (((j:ℝ)+1)*δ))
    ).mpr (fun j _ => hf _ (hg j) _ (hu j))
  filter_upwards [ht] with n hn u h
  rw [reference_heat m h]
  change free (u+δ) - 8 * free (u+M) ≤ _
  rcases le_total M u with h₀|h₀
  · have h₁ := free_anti (add_pos h hm) (by linarith : u+M ≤ 4*(u+δ))
    rw [scale_four (u+δ)]
    linarith only [h₁,diagonal_nonneg (hp n) u]
  let j := ⌊u/δ⌋₊
  have hj : j ∈ Finset.range (⌊M/δ⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right h₀ hd.le)))
  have h₁ : u ≤ ((j:ℝ)+1)*δ := ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u/δ))).le
  have h₂ : ((j:ℝ)+1)*δ ≤ u+δ := by
    rw [add_mul,one_mul]
    exact add_le_add_left ((le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg h.le hd.le))) _
  have h₃ := free_anti (hg j) h₂
  have h₄ := free_anti (add_pos h hm) (add_le_add_left h₀ M)
  exact (sub_le_sub h₃ (mul_le_mul_of_nonneg_left h₄ (by norm_num))).trans
    ((hn j hj).le.trans (diagonal_anti (hp n) (hi n) h h₁))

theorem planck_floor (hp : ∀ n k, 0 < k → 0 ≤ D n k) (hi : ∀ n, FinitePower (D n))
    (hf : ∀ u, 0 < u → Lower (fun n => diagonal (D n) u) (free u)) :
    Lower (fun n => luminosity (D n)) 1 := by
  intro y hy
  obtain ⟨m,hm⟩ := (reference_limit.eventually_const_lt hy).exists
  filter_upwards [reference_order hp hi hf m] with n hn
  refine lt_of_lt_of_le hm ?_
  simp only [Function.comp_def,luminosity_integral]
  exact planck_order (reference_integrable m) (hi n)
    (fun _ => gaussian_integrable (reference_integrable m))
    (fun _ => gaussian_integrable (hi n))
    (fun u hu => le_of_mul_le_mul_left (hn u hu) (by positivity : 0 < 2/π))

end HawkingRadiation.Leading
