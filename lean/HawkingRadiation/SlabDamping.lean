import HawkingRadiation.SlabHeat

/-! # A strict lower bound on every sufficiently short truncated Laplace test -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {a B θ x y d : ℝ} {v w K R f : ℝ → ℝ} (l h : Step)

private theorem win_eq (hf : Transformable f) (hx : 0 < x) :
    IntegrableOn (fun u => exp (-(x*u)) * (prob l h u * f u)) (Ioi 0) ∧
    laplace (fun u => prob l h u * f u) x = win l h (laplace f) x := by
  have he (u : ℝ) : exp (-(x*u)) * (prob l h u * f u) =
      exp (-((x+l.val)*u)) * f u - exp (-((x+l.val+h.val)*u)) * f u := by
    simp only [prob,add_mul,neg_add,exp_add]; ring
  unfold laplace win
  simp_rw [he]
  have hi := hf _ (add_pos hx l.property)
  have hj := hf _ (add_pos (add_pos hx l.property) h.property)
  exact ⟨hi.sub hj,integral_sub hi hj⟩

private theorem lose_eq (hf : Transformable f) (hx : 0 < x) :
    IntegrableOn (fun u => exp (-(x*u)) * ((1-prob l h u) * f u)) (Ioi 0) ∧
    laplace (fun u => (1-prob l h u) * f u) x = lose l h (laplace f) x := by
  have he (u : ℝ) : exp (-(x*u)) * ((1-prob l h u) * f u) =
      exp (-(x*u)) * f u - exp (-(x*u)) * (prob l h u * f u) := by ring
  have hp := win_eq l h hf hx
  rw [lose,← hp.2]
  unfold laplace
  simp_rw [he]
  exact ⟨(hf x hx).sub hp.1,integral_sub (hf x hx) hp.1⟩

theorem walk_integral {F : ℝ → ℝ} (n m j : ℕ) (hx : 0 < x)
    (hf : Transformable f) (he : ∀ y, 0 < y → laplace f y = F y) :
    IntegrableOn (fun u => average (prob l h u) n m j * (exp (-(x*u)) * f u)) (Ioi 0) ∧
      (∫ u in Ioi 0, average (prob l h u) n m j * (exp (-(x*u)) * f u)) =
        walk l h n m j F x := by
  induction m generalizing j f F with
  | zero =>
    simp only [walk,average,integral_const_mul,← he x hx]
    exact ⟨(hf x hx).const_mul _, rfl⟩
  | succ m ih =>
    obtain ⟨hi,hi'⟩ := ih (j+1) (f := fun u => prob l h u * f u)
      (F := win l h F) (fun _ hy => (win_eq l h hf hy).1) (by
        intro y hy
        rw [(win_eq l h hf hy).2,win,win,he _ (add_pos hy l.property),
          he _ (add_pos (add_pos hy l.property) h.property)])
    obtain ⟨hj,hj'⟩ := ih j (f := fun u => (1-prob l h u) * f u)
      (F := lose l h F) (fun _ hy => (lose_eq l h hf hy).1) (by
        intro y hy
        rw [(lose_eq l h hf hy).2,lose,lose,win,win,he _ hy,he _ (add_pos hy l.property),
          he _ (add_pos (add_pos hy l.property) h.property)])
    have hu (u : ℝ) : average (prob l h u) n (m+1) j * (exp (-(x*u)) * f u) =
        average (prob l h u) n m (j+1) * (exp (-(x*u)) * (prob l h u * f u)) +
        average (prob l h u) n m j * (exp (-(x*u)) * ((1-prob l h u) * f u)) := by
      rw [average]; ring
    simp_rw [hu]
    rw [integral_add hi hj,hi',hj',walk]
    exact ⟨hi.add hj,rfl⟩

def cut (y d u : ℝ) := (Ioi d).indicator (fun z => exp (-(y*z))) u

theorem cut_integrable (hf : Transformable f) (hy : 0 < y) (d : ℝ) :
    IntegrableOn (fun u => cut y d u * f u) (Ioi 0) := by
  unfold cut
  simp only [← indicator_mul_left]
  exact (hf _ hy).integrable.indicator measurableSet_Ioi

private theorem walk_bound {α β u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : d ≤ α) (hs : ∀ z, 0 < z → z ≤ α ∨ β ≤ z → prob l h z ≤ 1/32)
    (hu : 0 < u) (n : ℕ) :
    average (prob l h u) n n 0 * exp (-(x*u)) ≤
      4*n * (3/4)^n * exp (-(x*u)) + 4*n * exp (y*β) * cut y d u := by
  have hm := prob_mem l h hu
  by_cases hz : u ≤ α ∨ β ≤ u
  · have hc : 0 ≤ cut y d u := indicator_nonneg (fun _ _ => (exp_pos _).le) _
    exact (mul_le_mul_of_nonneg_right (average_small hm (hs u hu hz) n)
      (exp_pos _).le).trans (le_add_of_nonneg_right (by positivity))
  push Not at hz
  have ht : u ∈ Ioi d := hd.trans_lt hz.1
  rw [cut,indicator_of_mem ht, mul_assoc (4*(n:ℝ)) (exp (y*β)), ← exp_add]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (mul_le_mul_of_nonneg_right (average_cap hm n n 0 le_rfl) (exp_pos _).le).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_pos hx hu,mul_lt_mul_of_pos_left hz.2 hy]

private theorem walk_mass {α β z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : d ≤ α) (hs : ∀ u, 0 < u → u ≤ α ∨ β ≤ u → prob l h u ≤ 1/32)
    (hi : Transformable f) (hf : ∀ u, 0 < u → 0 ≤ f u)
    (hm : ∀ n : ℕ, n*z ≤ walk l h n n 0 (laplace f) x) :
    z ≤ 4 * exp (y*β) * ∫ u in Ioi 0, cut y d u * f u := by
  have he : ∀ᶠ n : ℕ in atTop, z ≤ 4 * (3/4)^n * laplace f x +
      4 * exp (y*β) * ∫ u in Ioi 0, cut y d u * f u := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨hp,hp'⟩ := walk_integral l h n n 0 hx hi (F := laplace f) (fun _ _ => rfl)
    have h₁ := (hi _ hx).integrable.const_mul (4*n * (3/4)^n)
    have h₂ := (cut_integrable hi hy d).integrable.const_mul (4*n * exp (y*β))
    have hu := setIntegral_mono_on hp (h₁.add h₂) measurableSet_Ioi
      (by
        intro u hu
        simpa only [add_mul,mul_assoc,Pi.add_apply] using
          mul_le_mul_of_nonneg_right (walk_bound l h hx hy hd hs hu n) (hf u hu))
    simp only [Pi.add_apply] at hu
    rw [hp',integral_add h₁ h₂,integral_const_mul,integral_const_mul] at hu
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : 0 < (n:ℝ))
    unfold laplace
    exact (hm n).trans (hu.trans (le_of_eq (by ring)))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul 4
  have hh := (ht.mul_const (laplace f x)).add_const (4 * exp (y*β) *
    ∫ u in Ioi 0, cut y d u * f u)
  simpa only [mul_zero,zero_mul,zero_add] using ge_of_tendsto hh he

/-- All sufficiently short truncations retain a fixed fraction of the
gain. No constant depends on the wall radius or either speed. -/
theorem heat_gain (hB : 0 < B) (hy : 0 < y) :
    ∃ α > 0, ∃ c > 0, ∀ {a θ : ℝ} {v w K R : ℝ → ℝ}, SlowSlab a B θ v w →
      Represents a v K → Represents a w R → (∀ u, 0 < u → K u ≤ R u) →
      ∀ d, d ≤ α → c*θ ≤ ∫ u in Ioi 0, cut y d u * (R u - K u) := by
  obtain ⟨α,hα,β,_,hs⟩ := prob_small (slow hB) (spread hB)
  have hc := amount_pos hB
  refine ⟨α,hα,amount B/(8*exp (y*β)),by positivity,?_⟩
  intro a θ v w K R s hK hR ho d hd
  have hi := hK.transformable (fun r hr => zero_lt_one.trans_le (s.lower r hr.le))
  have hj := hR.transformable (fun r hr => (zero_lt_one.trans_le (s.lower r hr.le)).trans_le
    (s.le r hr.le))
  have ht : Transformable (fun u => R u - K u) := by
    intro x hx; simp_rw [mul_sub]; exact (hj x hx).sub (hi x hx)
  have he : ∀ y, 0 < y → laplace (fun u => R u - K u) y = laplace R y - laplace K y := by
    intro x hx; simp only [laplace,mul_sub]; exact integral_sub (hj x hx) (hi x hx)
  have hm (n : ℕ) : n*(θ * amount B / 2) ≤
      walk (slow hB) (spread hB) n n 0 (laplace (fun u => R u - K u)) (low B/2) := by
    exact ge_of_tendsto (walk_limit (slow hB) (spread hB) n n 0
      (F := fun _ y => laplace R y - laplace K y)
      (fun z hz => by rw [he z hz]; exact tendsto_const_nhds) (half_pos (low_pos hB)))
      (Eventually.of_forall fun _ => s.walk_gain hB hK hR n)
  have hw := walk_mass (slow hB) (spread hB) (half_pos (low_pos hB)) hy hd hs ht
    (fun u hu => sub_nonneg.mpr (ho u hu)) hm
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hw]

end HawkingRadiation.Heat.Slab
