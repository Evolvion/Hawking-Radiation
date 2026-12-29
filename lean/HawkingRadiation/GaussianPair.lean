import HawkingRadiation.GaussianRiccati
import HawkingRadiation.GaussianVariation
import HawkingRadiation.GaussianOrdering

/-! Ordering optical densities at finite leads. Pair the forward flow of the
faster profile with the reverse flow of the slower one. Differentiating this
pairing is an exact finite change of speed, with no interpolation in speed. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real

namespace Inward

variable {a b c d : ℝ} (p : Inward a b) (q : Inward c d)

def interaction (R T x : ℝ) :=
  p.l x R*q.l x T/(1+p.l x R*q.l x T)

private lemma angular_diff {R : ℝ} (hr : R ∈ Icc a b) {y : ℝ} (hy : y ∈ Icc 0 1) :
    DifferencePositive (fun x => p.Z x R*y/(1-p.Z x R*y)) := by
  intro x t hx ht
  have he : positiveDiff (fun j => p.Z (grid x t j) R*y) := by
    intro n i
    simp_rw [mul_comm _ y,diff_scale]
    exact mul_nonneg hy.1 (p.Z_diff hr x t hx ht n i)
  apply he.fraction
  intro j
  have hz := p.Z_range (grid_pos hx ht j) hr
  exact (mul_le_of_le_one_right hz.1 hy.2).trans_lt hz.2

private lemma angular_integrable {R T x : ℝ} (hr : R ∈ Icc a b) (ht : T ∈ Icc c d)
    (hx : 0 < x) :
    IntervalIntegrable (variationRatio (p.u x R) (q.u x T)) volume 0 (π/2) := by
  have hz := p.Z_range hx hr
  have hw := q.Z_range hx ht
  have h₁ (θ : ℝ) : 1 - (1-p.u x R^2)*cos θ^2 ≠ 0 :=
    (sub_pos.mpr ((mul_le_of_le_one_right hz.1 (cos_sq_le_one θ)).trans_lt hz.2)).ne'
  have h₂ (θ : ℝ) : 1 - (1-q.u x T^2)*sin θ^2 ≠ 0 :=
    (sub_pos.mpr ((mul_le_of_le_one_right hw.1 (sin_sq_le_one θ)).trans_lt hw.2)).ne'
  apply Continuous.intervalIntegrable
  unfold variationRatio
  exact Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) h₁)
    (Continuous.div (by fun_prop) (by fun_prop) h₂)

/-- Nonnegative spectral differences of the two-sided interaction. -/
theorem interaction_diff {R T : ℝ} (hr : R ∈ Icc a b) (ht : T ∈ Icc c d) :
    DifferencePositive (p.interaction q R T) := by
  intro x e hx he n i
  let f (j : ℕ) := variationRatio (p.u (grid x e j) R) (q.u (grid x e j) T)
  have heq (j : ℕ) : p.interaction q R T (grid x e j) =
      1/π * ∫ θ in (0:ℝ)..π/2, f j θ :=
    (variation_identity (p.range _ (grid_pos hx he j) R hr)
      (q.range _ (grid_pos hx he j) T ht)).symm
  simp_rw [heq]
  rw [diff_scale,(diff_integral (f := f) (fun j =>
    p.angular_integrable q hr ht (grid_pos hx he j)) n i).2]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_div_two_pos.le ?_)
  intro θ _
  exact ((p.angular_diff hr ⟨sq_nonneg _,cos_sq_le_one θ⟩ x e hx he).mul
    (q.angular_diff ht ⟨sq_nonneg _,sin_sq_le_one θ⟩ x e hx he)) n i

end Inward

/-- Left reflection and log amplitude at imaginary frequency. -/
structure Forward (a b : ℝ) (A : ℂ → ℂ) extends Inward a b where
  L : ℝ → ℝ → ℝ
  initial : ∀ x > 0, L x a = 0
  final : ∀ x > 0, L x b = log ‖A (Complex.I*√x)‖
  regular : ∀ x > 0, ContinuousOn (L x) (Icc a b)
  growth : ∀ x > 0, ∀ R ∈ Ioo a b, HasDerivAt (L x) (β R*l x R) R

namespace Forward
variable {a b : ℝ} {A B : ℂ → ℂ} (p : Forward a b A)
  (q : Forward a b B) (r : Inward (-b) (-a))

def pair (x R : ℝ) := p.L x R + log (1+p.l x R*r.l x (-R))

private lemma flipped {R : ℝ} (hr : R ∈ Icc a b) : -R ∈ Icc (-b) (-a) :=
  ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩

private lemma pair_pos {x R : ℝ} (hx : 0 < x) (hr : R ∈ Icc a b) :
    0 < 1+p.l x R*r.l x (-R) :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (p.range x hx R hr).1 (r.range x hx _ (flipped hr)).1)

lemma pair_cont {x : ℝ} (hx : 0 < x) : ContinuousOn (p.pair r x) (Icc a b) := by
  have hr : ContinuousOn (fun R => r.l x (-R)) (Icc a b) :=
    (r.cont x hx).comp continuousOn_id.neg (fun _ h => flipped h)
  exact (p.regular x hx).add ((continuousOn_const.add ((p.cont x hx).mul hr)).log
    (fun _ h => (p.pair_pos r hx h).ne'))

lemma pair_deriv {x R : ℝ} (hx : 0 < x) (hr : R ∈ Ioo a b) (hβ : p.β R = r.β (-R)) :
    HasDerivAt (p.pair r x) (r.β (-R)*r.l x (-R) +
      2*√x*(r.v (-R)-p.v R)*p.interaction r R (-R) x) R := by
  have hh := (r.flow x hx (-R) ⟨neg_lt_neg hr.2,neg_lt_neg hr.1⟩).comp R (hasDerivAt_id' R).neg
  have hn := p.pair_pos r hx (Ioo_subset_Icc_self hr)
  refine ((p.growth x hx R hr).add
    ((((p.flow x hx R hr).mul hh).const_add 1).log hn.ne')).congr_deriv ?_
  unfold Inward.interaction
  simp only [Function.comp_apply,Pi.mul_apply,hβ]
  field_simp
  ring

/-- The finite change of optical density has nonnegative alternating spectral
differences of every order. The reverse ratio uses the slower optical profile. -/
theorem ordering_diff (hab : a ≤ b)
    (rates : ∀ R ∈ Ioo a b, p.β R = r.β (-R) ∧ q.β R = r.β (-R) ∧
      p.v R ≤ q.v R ∧ q.v R = r.v (-R)) :
    DifferencePositive (imaginaryDifference A B) := by
  intro x d hx hd n i
  let z := grid x d
  have hz (j : ℕ) : 0 < z j := grid_pos hx hd j
  let F (j : ℕ) (R : ℝ) := (p.pair r (z j) R - q.pair r (z j) R)/√(z j)
  let G (j : ℕ) (R : ℝ) := 2*(q.v R-p.v R)*p.interaction r R (-R) (z j)
  have hc (j : ℕ) : ContinuousOn (F j) (Icc a b) :=
    ((p.pair_cont r (hz j)).sub (q.pair_cont r (hz j))).div_const _
  have hder (j : ℕ) (R : ℝ) (hr : R ∈ Ioo a b) : HasDerivAt (F j) (G j R) R := by
    obtain ⟨h₁,h₂,_,hv⟩ := rates R hr
    refine (((p.pair_deriv r (hz j) hr h₁).sub (q.pair_deriv r (hz j) hr h₂)).div_const
      (√(z j))).congr_deriv ?_
    unfold G
    rw [← hv, sub_self]
    have := sqrt_pos.mpr (hz j)
    field_simp
    ring
  have hm : MonotoneOn (fun R => diff (fun j => F j R) n i) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (diff_cont hc n i)
      (f' := fun R => diff (fun j => G j R) n i) ?_ ?_
    · rw [interior_Icc]
      exact fun R hr => (diff_deriv (f := F) (g := fun j => G j R)
        (fun j => hder j R hr) n i).hasDerivWithinAt
    · rw [interior_Icc]
      intro R hr
      have h := Ioo_subset_Icc_self hr
      unfold G
      rw [diff_scale]
      exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (rates R hr).2.2.1))
        (p.interaction_diff r h (flipped h) x d hx hd n i)
  have h₀ (j : ℕ) : F j a = 0 := by
    simp [F,pair,p.initial _ (hz j),q.initial _ (hz j),p.start _ (hz j),q.start _ (hz j)]
  have he (j : ℕ) : F j b = imaginaryDifference A B (grid x d j) := by
    simp only [F,pair,r.start _ (hz j),p.final _ (hz j),q.final _ (hz j),
      mul_zero,add_zero,log_one]
    rfl
  have hstart : diff (fun _ => 0) n i = 0 := by
    cases n with
    | zero => rfl
    | succ n => exact diff_const _ _ _
  have hu := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simpa only [h₀,he,hstart] using hu

/-- Finite-lead Gaussian comparison from the differential systems. -/
theorem gaussian_order (ha : BoundedAmplitude A) (hb : BoundedAmplitude B)
    (hab : a ≤ b)
    (rates : ∀ R ∈ Ioo a b, p.β R = r.β (-R) ∧ q.β R = r.β (-R) ∧
      p.v R ≤ q.v R ∧ q.v R = r.v (-R))
    {s : ℝ} (hs : 0 < s) : cost s (probability B) ≤ cost s (probability A) :=
  gaussian_ordering_of_diff ha hb (p.ordering_diff q r hab rates) hs

end Forward

end HawkingRadiation.Uniform
