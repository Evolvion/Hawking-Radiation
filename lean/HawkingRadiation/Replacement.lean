import HawkingRadiation.ReplacementEnergy

/-!
# Pointwise cost of replacing the incoming wave by a reflecting wall

A real cross-term bound gives a relative error proportional to |Re M|/√t.
This tends to zero even with a moving wall satisfying only a²/t → 0.
The estimate is one-sided and requires no a priori upper bound on the loss.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {a b k h t : ℝ} {P Q : Solution g k (Ioi t)}
  {w : Wave g k (Ioi t)}

/-- Constants independent of frequency and geometry once the speed
floor is fixed. -/
def diskBound (h : ℝ) : ℝ := exp (3 / h) / (h * (5 / 6)) ^ 2

def wallBound (h : ℝ) : ℝ := 2 * h ^ 2 * diskBound h ^ 2 + 8 / h ^ 2

namespace Outgoing

theorem disk_at_cut (ho : Outgoing P) (hw : Reflecting w a) (hg : Speed g t)
    (hk : 0 < k) (ha : t < a) (hab : a ≤ b) (hh : 0 < h)
    (hf : ∀ r ∈ Icc a b, h ≤ g r) (hkb : k * b = h) :
    Complex.normSq (P.M a - (θ w a b : ℂ)) ≤ (k * a) ^ 4 * diskBound h ^ 2 := by
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < w.u x :=
    lt_of_lt_of_le (by norm_num) (hw.field_floor hg hk ha hh hf hkb.le hx)
  have he : H g k b (w.u b) ≤ diskBound h := by
    unfold H diskBound
    rw [hkb]
    have ht : tail g b / k ≤ 3 / h := by
      rw [← hkb, mul_comm, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (hg.tail_bound (ha.trans_le hab)) hk.le
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr ht)
      (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (hw.field_floor hg hk ha hh hf hkb.le (right_mem_Icc.mpr hab)) hh.le) 2)
  have hn := ho.N_pos hg.start hk ha
  have hd : 0 ≤ diskBound h := hn.le.trans ((ho.wall_density hw hg hk ha hab hp).trans he)
  refine (ho.disk hw hg hk ha hab hp).trans ?_
  rw [ho.M_im hg.start ha, show (k * a) ^ 4 * diskBound h ^ 2 =
    ((k * a) ^ 2 * diskBound h) * ((k * a) ^ 2 * diskBound h) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((ho.wall_density hw hg hk ha hab hp).trans he) (sq_nonneg _))
    (by positivity) (by positivity)

theorem impedance_bound (ho : Outgoing P) (hw : Reflecting w a) (hg : Speed g t)
    (hk : 0 < k) (ha : t < a) (hab : a ≤ b) (hh : 0 < h)
    (hf : ∀ r ∈ Icc a b, h ≤ g r) (hkb : k * b = h) :
    Complex.normSq (P.M a) ≤ wallBound h * (k * a) ^ 2 := by
  have hd := ho.disk_at_cut hw hg hk ha hab hh hf hkb
  have hθ := hw.θ_bounds hg hk ha hab hh hf hkb.le
  have he := pow_le_pow_left₀ hθ.1 hθ.2 2
  have ha₀ := hg.radius_pos ha
  have hm := pow_le_pow_left₀ (mul_pos hk ha₀).le
    ((mul_le_mul_of_nonneg_left hab hk.le).trans_eq hkb) 2
  have hf₁ := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ (k * a) ^ 2 * diskBound h ^ 2 by positivity)
  have hθ' : (2 * k * a / h) ^ 2 = 4 / h ^ 2 * (k * a) ^ 2 := by ring
  rw [hθ'] at he
  rw [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero] at hd
  rw [Complex.normSq_apply, wallBound, show 8 / h ^ 2 = 2 * (4 / h ^ 2) by ring]
  nlinarith only [hd, he, hf₁, sq_nonneg ((P.M a).re - 2 * θ w a b),
    sq_nonneg (P.M a).im]

end Outgoing

private theorem cross_term {z v : ℂ} (hc : Contractive z v) (m : ℝ) (ht : 0 < t) :
    2 * m * (z.re * v.re + z.im * v.im) ≤
      |m| / √t * (1 - Complex.normSq z + t) := by
  have h₀ := sub_nonneg.mpr hc.rows.1
  have hp := Real.sqrt_pos.mpr ht
  have hs : 2 * √(1 - Complex.normSq z) * √t ≤ 1 - Complex.normSq z + t := by
    nlinarith only [sq_nonneg (√(1 - Complex.normSq z) - √t), sq_sqrt h₀, sq_sqrt ht.le]
  calc
    _ ≤ |2 * m * (z.re * v.re + z.im * v.im)| := le_abs_self _
    _ ≤ 2 * |m| * √(1 - Complex.normSq z) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hc.cross (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg m)]

theorem Contractive.impedance {z v : ℂ} (hc : Contractive z v) (M : ℂ) (ht : 0 < t) :
    Complex.normSq (z + M * v) ≤ Complex.normSq z +
      |M.re| / √t * (1 - Complex.normSq z + t) + Complex.normSq M -
      2 * M.im * wedge z v := by
  have he : rowNorm 1 M z v = Complex.normSq z +
      2 * M.re * (z.re * v.re + z.im * v.im) + Complex.normSq M * Complex.normSq v := by
    simp only [rowNorm, Complex.normSq_apply, Complex.one_re, Complex.one_im]
    ring
  have hd := normSq_identity 1 M z v
  rw [one_mul, he, show wedge 1 M = M.im by simp [wedge]] at hd
  rw [hd]
  exact sub_le_sub_right (add_le_add (add_le_add_right (cross_term hc M.re ht) _)
    (mul_le_of_le_one_right (Complex.normSq_nonneg _) hc.rows.2)) _

/-- Finite replacement inequality. The coefficient on the retained fraction
approaches one and its additive errors vanish as the wall recedes. -/
theorem Outgoing.replacement (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t)
    (hk : 0 < k) (ha : t < a) :
    ((1 - Complex.normSq (Q.field a)) / t * (1 - |(P.M a).re| / √t) -
      (|(P.M a).re| / √t + Complex.normSq (P.M a) / t + 2 * k ^ 2 * t * P.N a)) *
        P.N a ≤ (P.D Q a - P.N a) / t := by
  let d := Complex.normSq (Q.field a + P.M a * Q.velocity a)
  have hf := ho.F_ne_zero ht.le hk ha
  have hd : 0 < d := by
    apply Complex.normSq_pos.mpr
    intro hz
    have he : P.W Q a = 0 := by
      rw [Solution.W]
      unfold Solution.M at hz
      field_simp at hz
      linear_combination hz
    exact (Complex.normSq_pos.mp (ho.W_pos hi ht hk ha)) he
  have hn := ho.N_pos ht.le hk ha
  have h₁ := (hi.contracts ht ha).impedance (P.M a) ht
  rw [hi.area ht ha, ho.M_im ht.le ha,
    show 2 * ((k * a) ^ 2 * P.N a) * (-(t / a) ^ 2) = -(2 * k ^ 2 * t ^ 2 * P.N a)
      by have ha₀ := ht.trans ha; field_simp] at h₁
  have he : 2 - d ≤ 1 / d := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (d - 1)]
  have he' : P.N a * (2 - d) ≤ P.D Q a := by
    rw [ho.wall_eq ht hk ha]
    exact (mul_le_mul_of_nonneg_left he hn.le).trans_eq (by unfold d; ring)
  change d ≤ _ at h₁
  rw [le_div_iff₀ ht, mul_right_comm, sub_mul, add_mul, add_mul, div_mul_cancel₀ _ ht.ne',
    mul_right_comm, div_mul_cancel₀ _ ht.ne']
  linarith only [he', mul_le_mul_of_nonneg_left h₁ hn.le]

section Sequences

variable {g : ℕ → ℝ → ℝ} {a t : ℕ → ℝ} {x : ℝ}
  {P Q : ∀ n, Solution (g n) k (Ioi (t n))}
  {w : ∀ n, Wave (g n) k (Ioi (t n))}

theorem wall_tendsto_zero (ht : ∀ n, 0 < t n) (ha : ∀ n, t n < a n)
    (hc : Tendsto t atTop (𝓝 0)) (hr : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have he := (hr.mul hc).sqrt
  rw [zero_mul, sqrt_zero] at he
  apply he.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (ht n).ne', sqrt_sq ((ht n).trans (ha n)).le]

theorem impedance_limit (ho : ∀ n, Outgoing (P n)) (hw : ∀ n, Reflecting (w n) (a n))
    (hg : ∀ n, Speed (g n) (t n)) (hk : 0 < k) (ht : ∀ n, 0 < t n)
    (ha : ∀ n, t n < a n) (hc : Tendsto t atTop (𝓝 0))
    (hr : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0)) (hh : 0 < h)
    (hf : ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) (h / k), h ≤ g n r) :
    Tendsto (fun n => Complex.normSq ((P n).M (a n)) / t n) atTop (𝓝 0) := by
  have hz := wall_tendsto_zero ht ha hc hr
  have he := hr.const_mul (wallBound h * k ^ 2)
  rw [mul_zero] at he
  refine tendsto_const_nhds.squeeze' he
    (Eventually.of_forall fun n => div_nonneg (Complex.normSq_nonneg _) (ht n).le) ?_
  filter_upwards [hf, hz.eventually_lt_const (div_pos hh hk)] with n hn hb
  have h₀ := (ho n).impedance_bound (hw n) (hg n) hk (ha n) hb.le hh hn
    (mul_div_cancel₀ _ hk.ne')
  exact (div_le_div_of_nonneg_right h₀ (ht n).le).trans_eq (by ring)

/-- Pointwise replacement at any moving wall with a²/t → 0. The value
of x can be arbitrary, even when the rescaled losses are unbounded. -/
theorem replacement_lower (ho : ∀ n, Outgoing (P n)) (hi : ∀ n, Incoming (Q n))
    (hw : ∀ n, Reflecting (w n) (a n)) (hg : ∀ n, Speed (g n) (t n))
    (hk : 0 < k) (ht : ∀ n, 0 < t n) (ha : ∀ n, t n < a n) (hc : Tendsto t atTop (𝓝 0))
    (hr : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0)) (hh : 0 < h)
    (hf : ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) (h / k), h ≤ g n r)
    (hn : Tendsto (fun n => (P n).N (a n)) atTop (𝓝 1))
    (hl : Lower (fun n => (1 - Complex.normSq ((Q n).field (a n))) / t n) x) :
    Lower (fun n => ((P n).D (Q n) (a n) - (P n).N (a n)) / t n) x := by
  have hm := impedance_limit ho hw hg hk ht ha hc hr hh hf
  have he : Tendsto (fun n => |((P n).M (a n)).re| / √(t n)) atTop (𝓝 0) := by
    have hu := hm.sqrt
    rw [sqrt_zero] at hu
    refine tendsto_const_nhds.squeeze hu
      (fun n => div_nonneg (abs_nonneg _) (sqrt_nonneg _)) ?_
    intro n
    dsimp only
    rw [sqrt_div (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, sqrt_sq (norm_nonneg _)]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (sqrt_nonneg _)
  have he' := he.const_sub 1
  rw [sub_zero] at he'
  have he₀ := ((he.add hm).add ((hc.const_mul (2 * k ^ 2)).mul hn)).neg
  rw [mul_zero, zero_mul, add_zero, add_zero, neg_zero] at he₀
  have he₁ := ((hl.mul_tendsto he' zero_lt_one).add_error he₀).mul_tendsto hn zero_lt_one
  rw [mul_one, mul_one] at he₁
  apply he₁.mono
  filter_upwards with n
  simpa only [Pi.neg_apply, sub_eq_add_neg] using (ho n).replacement (hi n) (ht n) hk (ha n)

end Sequences

/-- Thermal version. Pointwise flatness and the near-wall floor now
imply the required density normalization. -/
theorem thermal_replacement_lower {e : ℕ → Exterior} {a t : ℕ → ℝ} {x : ℝ}
    {P Q : ∀ n, Solution (thermal (e n) (t n)) k (Ioi (t n))}
    {w : ∀ n, Wave (thermal (e n) (t n)) k (Ioi (t n))}
    (ho : ∀ n, Outgoing (P n)) (hi : ∀ n, Incoming (Q n)) (hw : ∀ n, Reflecting (w n) (a n))
    (hk : 0 < k) (ht : ∀ n, 0 < t n) (ha : ∀ n, t n < a n) (hc : Tendsto t atTop (𝓝 0))
    (hr : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0)) (hh : 0 < h)
    (hf : ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) (h / k), h ≤ thermal (e n) (t n) r)
    (hflat : ∀ r, 0 < r → Tendsto (fun n => thermal (e n) (t n) r) atTop (𝓝 1))
    (hl : Lower (fun n => (1 - Complex.normSq ((Q n).field (a n))) / t n) x) :
    Lower (fun n => ((P n).D (Q n) (a n) - (P n).N (a n)) / t n) x := by
  have hg (n : ℕ) := thermal_speed (e n) (ht n)
  have he := thermal_floor_extend ht ha (div_pos hh hk) hflat hf
  have hn := density_limit ho hw hg hk ha (wall_tendsto_zero ht ha hc hr) hflat
    (lt_min hh (by norm_num : (0 : ℝ) < 1 / 2)) he
  exact replacement_lower ho hi hw hg hk ht ha hc hr hh hf hn hl

end HawkingRadiation.Transfer
