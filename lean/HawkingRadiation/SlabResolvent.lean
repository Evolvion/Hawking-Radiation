import HawkingRadiation.SlabLead

/-!
# Resolvent tests for a slow slab

A continuous tent replaces a square bump so that the ordinary finite-lead
ODE applies through the ends of the slab. The gain is uniform in the
height and requires no differentiation of infinite-volume solutions.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {a b x B r θ : ℝ} {v u q u' q' : ℝ → ℝ}

def bump (B r : ℝ) := max (1 - |2 * r / B - 3|) 0

def test (B r : ℝ) := bump B r / r ^ 2

def amount (B : ℝ) := ∫ r in B..2*B, test B r

def changeSpeed (B θ r : ℝ) := θ * bump B r

theorem bump_bounds (B r : ℝ) : bump B r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) zero_le_one⟩

theorem bump_zero (hB : 0 < B) (hr : r ∉ Icc B (2 * B)) : bump B r = 0 := by
  apply max_eq_right
  rw [sub_nonpos, le_abs]
  by_cases h : r < B
  · right
    have hu : 2 * r / B < 2 := (div_lt_iff₀ hB).mpr (by linarith)
    linarith
  · left
    have hu : 4 < 2 * r / B := (lt_div_iff₀ hB).mpr (by
      have hh := lt_of_not_ge (fun h' => hr ⟨le_of_not_gt h, h'⟩)
      linarith)
    linarith

theorem test_continuous (B : ℝ) (ha : 0 < a) : ContinuousOn (test B) (Icc a b) := by
  intro r hr
  have hr₀ := ha.trans_le hr.1
  apply ContinuousAt.continuousWithinAt
  unfold test bump
  fun_prop (disch := positivity)

theorem amount_pos (hB : 0 < B) : 0 < amount B := by
  have hl : B < 2 * B := by linarith
  have hi : 3 * B / 2 ∈ Icc B (2 * B) := ⟨by linarith, by linarith⟩
  have he : 0 < test B (3 * B / 2) := by
    rw [test, bump, show 2 * (3 * B / 2) / B = 3 by field_simp, sub_self, abs_zero,
      sub_zero, max_eq_left zero_le_one]
    positivity
  have hm := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0:ℝ)) hl continuousOn_const (test_continuous B hB)
    (fun r _ => div_nonneg (bump_bounds B r).1 (sq_nonneg _)) ⟨_, hi, he⟩
  rw [intervalIntegral.integral_zero] at hm
  exact hm

theorem amount_eq (hB : 0 < B) (ha : 0 < a) (ha' : a ≤ B / 2) (hb : 8 * B ≤ b) :
    (∫ r in a..b, test B r) = amount B := by
  have ht := test_continuous B ha (b := b)
  have h₁ : a ≤ B := by linarith
  have h₂ : B ≤ 2 * B := by linarith
  have h₃ : 2 * B ≤ b := by linarith
  have h₄ : (∫ r in a..B, test B r) = 0 := by
    rw [intervalIntegral.integral_of_le h₁]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    by_cases h : x = B
    · rw [test, bump, h, mul_div_cancel_right₀ _ hB.ne']
      norm_num
    rw [test, bump_zero hB (fun hu => h (le_antisymm hx.2 hu.1)), zero_div]
  have h₅ : (∫ r in 2*B..b, test B r) = 0 := by
    rw [intervalIntegral.integral_of_le h₃]
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun x hx => by rw [test, bump_zero hB (fun hu => hx.1.not_ge hu.2), zero_div]
  have hi (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      IntervalIntegrable (test B) volume x y :=
    (ht.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ le_rfl h₃ (h₁.trans h₂)) (hi _ _ (h₁.trans h₂) le_rfl h₃),
    ← intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl (h₂.trans h₃) h₁)
    (hi _ _ h₁ h₃ h₂), h₄, h₅, zero_add, add_zero, amount]

def product (u q u' q' : ℝ → ℝ) (x r : ℝ) :=
  q r * q' r - (sqrt x * r ^ 2 * u r) * (sqrt x * r ^ 2 * u' r)

theorem cross_eq (hx : 0 < x) (hr : 0 < r) :
    cross (changeSpeed B θ) u q u' q' x r =
      θ * test B r * product u q u' q' x r := by
  unfold cross changeSpeed test product
  field_simp
  ring_nf
  rw [sq_sqrt hx.le]
  ring

theorem product_lower {v' : ℝ → ℝ} (hB : 0 < B)
    (h : Lead a b v u q (low B)) (h' : Lead a b v' u' q' (low B))
    (hv : ∀ s ∈ Icc a b, v s ≤ 3) (hv' : ∀ s ∈ Icc a b, v' s ≤ 3)
    (ha : a ≤ B / 2) (hb : 8 * B ≤ b) (hr : r ∈ Icc B (2 * B)) :
    1 / 2 ≤ product u q u' q' (low B) r := by
  have hr' : r ∈ Icc a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hu := h'.field_pos hr'
  have he := mul_le_mul (low_flux hB h hv ha hb hr) (low_flux hB h' hv' ha hb hr)
    (by norm_num) (h.flux_pos hr').le
  have hf := mul_le_mul (low_field hB h hv ha hb hr) (low_field hB h' hv' ha hb hr)
    (by positivity) (by norm_num)
  unfold product
  linarith

theorem product_upper {v' : ℝ → ℝ}
    (h : Lead a b v u q x) (h' : Lead a b v' u' q' x) (hr : r ∈ Icc a b) :
    product u q u' q' x r ≤ q r := by
  have hu := h.field_pos hr
  have hu' := h'.field_pos hr
  exact (sub_le_self _ (by positivity :
    0 ≤ (sqrt x * r ^ 2 * u r) * (sqrt x * r ^ 2 * u' r))).trans
      (mul_le_of_le_one_right (h.flux_pos hr).le (h'.flux_le hr))

/-- The order on the two wall resolvents can be tested using the
normalized Wronskian of the two ODEs. -/
theorem finite_test (hB : 0 < B) (hθ : 0 ≤ θ)
    (h : Lead a b v u q x) (h' : Lead a b (fun r => v r + changeSpeed B θ r) u' q' x)
    (hv : ∀ s ∈ Icc a b, 1 ≤ v s) (hv' : ∀ s ∈ Icc a b, v s + changeSpeed B θ s ≤ 3)
    (ha : a ≤ B / 2) (hb : 8 * B ≤ b) :
    (x = low B → θ * amount B * (1 / 2) ≤ u' a - u a) ∧
    u' a - u a ≤ θ * amount B ∧
    (x = high B → u' a - u a ≤ θ * amount B * (1 / 128)) := by
  have hw : ContinuousOn (changeSpeed B θ) (Icc a b) := by
    unfold changeSpeed bump
    fun_prop
  have h₀ : Lead a b (blend v (changeSpeed B θ) 0) u q x := by unfold blend; simpa using h
  have h₁ : Lead a b (blend v (changeSpeed B θ) 1) u' q' x := by unfold blend; simpa using h'
  have he := cross_identity hw h₀ h₁
  rw [sub_zero, one_mul] at he
  have hi := (cross_continuous hw h₀ h₁).intervalIntegrable_of_Icc h.order (μ := volume)
  have ht (c : ℝ) := ((continuousOn_const (c := θ)).mul (test_continuous B h.left (b := b))
    |>.mul (continuousOn_const (c := c))).intervalIntegrable_of_Icc h.order (μ := volume)
  have ht' (c : ℝ) : (∫ r in a..b, θ * test B r * c) = θ * amount B * c := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      amount_eq hB h.left ha hb]
  have hp (s : ℝ) : 0 ≤ θ * test B s :=
    mul_nonneg hθ (div_nonneg (bump_bounds B s).1 (sq_nonneg _))
  have hr (s : ℝ) (hs : s ∈ Icc a b) := cross_eq (u := u) (q := q) (u' := u') (q' := q')
    (B := B) (θ := θ) h.energy (h.radius hs)
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [← ht']
    apply intervalIntegral.integral_mono_on h.order (ht _) hi
    intro s hs
    rw [hr s hs]
    by_cases hs' : s ∈ Icc B (2 * B)
    · apply mul_le_mul_of_nonneg_left _ (hp s)
      refine product_lower hB h h' ?_ hv' ha hb hs'
      exact fun r h' => le_trans (le_add_of_nonneg_right
        (mul_nonneg hθ (bump_bounds B r).1)) (hv' r h')
    · simp [test, bump_zero hB hs']
  · rw [← mul_one (θ * amount B), ← ht']
    apply intervalIntegral.integral_mono_on h.order hi (ht _)
    intro s hs
    rw [hr s hs]
    exact mul_le_mul_of_nonneg_left ((product_upper h h' hs).trans (h.flux_le hs)) (hp s)
  · rintro rfl
    rw [← ht']
    apply intervalIntegral.integral_mono_on h.order hi (ht _)
    intro s hs
    rw [hr s hs]
    by_cases hs' : s ∈ Icc B (2 * B)
    · exact mul_le_mul_of_nonneg_left ((product_upper h h' hs).trans
        (high_flux hB h hv ha hb hs')) (hp s)
    · simp [test, bump_zero hB hs']

end HawkingRadiation.Heat.Slab
