import HawkingRadiation.ScatteringFlat

/-!
# Comparing reflecting waves on a bounded interval

Subtract the forced flux of the second solution before taking the
difference energy. This avoids a logarithm at the moving lower endpoint.
The contraction estimate is polynomial in the outer radius.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer.Far

variable {g j : ℝ → ℝ} {a B t m k r h Δ : ℝ}
  {w : Wave g k (Ioi t)} {v : Wave j k (Ioi m)}

private theorem divide_flux {F : ℝ → ℝ} (ha : 0 < a) (har : a ≤ r)
    (C : ℝ) (hc : 0 ≤ C) (h₀ : F a = 0)
    (hd : ∀ x ∈ Icc a r, ∃ d, HasDerivAt F d x ∧ |d| ≤ C * r) :
    |F r| ≤ C * r ^ 2 := by
  rcases har.eq_or_lt with he | hl
  · rw [← he, h₀, abs_zero]; positivity
  have hf (x : ℝ) (hx : x ∈ Icc a r) : DifferentiableAt ℝ F x :=
    (hd x hx).choose_spec.1.differentiableAt
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope F hl
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  obtain ⟨d, h₁, h₂⟩ := hd x (Ioo_subset_Icc_self hx)
  rw [← h₁.deriv, he, h₀, sub_zero, abs_div, abs_of_pos (sub_pos.mpr hl),
    div_le_iff₀ (sub_pos.mpr hl)] at h₂
  exact h₂.trans (by nlinarith only [mul_nonneg (mul_nonneg hc ha.le) (ha.trans hl).le])

theorem velocity (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k) (ha : t < a)
    (har : a ≤ r) (hh : 0 < h) (hf : ∀ x ∈ Icc a r, h ≤ g x) :
    |w.v r| ≤ k * r / h := by
  have ha₀ := hg.radius_pos ha
  have hr₀ := ha₀.trans_le har
  have he := divide_flux (F := fun x => x ^ 2 * w.v x) ha₀ har (k * r / h)
    (by positivity) (by rw [hw.2, mul_zero]) (by
      intro x hx
      refine ⟨_, w.dflux (ha.trans_le hx.1), ?_⟩
      have hp := hg.pos (ha.trans_le hx.1)
      have hu := (hw.component_bounds hg ha hx.1).1
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * x ^ 2),
        abs_of_pos hp, div_mul_eq_mul_div]
      refine div_le_div₀ (by positivity) ?_ hh (hf x hx)
      refine (mul_le_of_le_one_right (by positivity) hu).trans ?_
      rw [mul_assoc k r r, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha₀.trans_le hx.1).le hx.2 2) hk.le)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm] at he
  exact le_of_mul_le_mul_right he (sq_pos_of_pos hr₀)

theorem reciprocal_gap {x : ℝ} (hx : 0 < x) (hh : 0 < h) (hg : h ≤ g x)
    (hj : h ≤ j x) (hd : |x * (g x - j x)| ≤ Δ) :
    |1 / g x - 1 / j x| ≤ Δ / h ^ 2 / x := by
  have h₀ := hh.trans_le hg
  have h₁ := hh.trans_le hj
  have hp := (abs_nonneg _).trans hd
  rw [show 1 / g x - 1 / j x = -(g x - j x) / (g x * j x) by field_simp; ring,
    abs_div, abs_neg, abs_of_pos (mul_pos h₀ h₁)]
  rw [abs_mul, abs_of_pos hx] at hd
  have he := mul_le_mul hg hj hh.le h₀.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hp, mul_le_mul_of_nonneg_right hd (sq_nonneg h)]

def forcing (g : ℝ → ℝ) (v : Wave j k (Ioi m)) (x : ℝ) :=
  -(k * x ^ 2 * v.u x) * (1 / g x - 1 / j x)

def impulse (g : ℝ → ℝ) (v : Wave j k (Ioi m)) (a x : ℝ) :=
  ∫ u in a..x, forcing g v u

def offset (g : ℝ → ℝ) (v : Wave j k (Ioi m)) (a x : ℝ) :=
  impulse g v a x / x ^ 2

theorem dimpulse (v : Wave j k (Ioi m)) (hg : Speed g t) (hj : Speed j m)
    (ha : t < a) (hm : m < a) (hr : a ≤ r) :
    HasDerivAt (impulse g v a) (forcing g v r) r := by
  have hc : ContinuousOn (forcing g v) (Ioi (max t m)) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (mem_Ioi.mp hx)
    have hg₀ := (hg.pos h₁).ne'
    have hj₀ := (hj.pos h₂).ne'
    have hu := (v.du h₂).continuousAt
    have hg' := (hg.diff h₁).continuousAt
    have hj' := (hj.diff h₂).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold forcing
    fun_prop
  have h₀ := max_lt ha hm
  have h₁ : r ∈ Ioi (max t m) := h₀.trans_le hr
  have hs : Icc a r ⊆ Ioi (max t m) := fun _ hx => h₀.trans_le hx.1
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hs).intervalIntegrable_of_Icc hr)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi _ h₁)
    (hc.continuousAt (isOpen_Ioi.mem_nhds h₁))

theorem doffset (v : Wave j k (Ioi m)) (hg : Speed g t) (hj : Speed j m)
    (ha : t < a) (hm : m < a) (hr : a ≤ r) :
    HasDerivAt (offset g v a)
      (-(k * v.u r) * (1 / g r - 1 / j r) - 2 * offset g v a r / r) r := by
  have hr₀ := hg.radius_pos (ha.trans_le hr)
  refine ((dimpulse v hg hj ha hm hr).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (pow_ne_zero 2 hr₀.ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, offset, forcing]
  field_simp

theorem offset_bound (hv : Reflecting v a) (hg : Speed g t) (hj : Speed j m)
    (hk : 0 < k) (ha : t < a) (hm : m < a) (hr : a ≤ r)
    (hh : 0 < h) (hΔ : 0 ≤ Δ) (hf : ∀ x ∈ Icc a r, h ≤ g x ∧ h ≤ j x)
    (hd : ∀ x ∈ Icc a r, |x * (g x - j x)| ≤ Δ) :
    |offset g v a r| ≤ k * Δ / h ^ 2 := by
  have ha₀ := hg.radius_pos ha
  have hr₀ := ha₀.trans_le hr
  rw [offset, abs_div, abs_of_nonneg (sq_nonneg r), div_le_iff₀ (by positivity)]
  refine divide_flux ha₀ hr _ (by positivity) (by simp [impulse]) ?_
  intro x hx
  refine ⟨_, dimpulse v hg hj ha hm hx.1, ?_⟩
  have hx₀ := ha₀.trans_le hx.1
  have hu := (hv.component_bounds hj hm hx.1).1
  rw [forcing, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k * x ^ 2)]
  have he := reciprocal_gap hx₀ hh (hf x hx).1 (hf x hx).2 (hd x hx)
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) hu) he
    (abs_nonneg _) (by positivity)).trans ?_
  field_simp
  rw [mul_comm x]
  exact mul_le_mul_of_nonneg_left hx.2 hΔ

def drive (g : ℝ → ℝ) (v : Wave j k (Ioi m)) (a r : ℝ) :=
  k * (offset g v a r / g r + (1 / g r - 1 / j r) * v.v r)

def driveBound (h k : ℝ) := 2 * k ^ 2 / h ^ 3

theorem drive_bound (hv : Reflecting v a)
    (hg : Speed g t) (hj : Speed j m) (hk : 0 < k) (ha : t < a) (hm : m < a)
    (hr : a ≤ r) (hh : 0 < h) (hΔ : 0 ≤ Δ) (hf : ∀ x ∈ Icc a r, h ≤ g x ∧ h ≤ j x)
    (hd : ∀ x ∈ Icc a r, |x * (g x - j x)| ≤ Δ) :
    |drive g v a r| ≤ driveBound h k * Δ := by
  have hh' := right_mem_Icc.mpr hr
  have hr₀ := hg.radius_pos (ha.trans_le hr)
  have he := offset_bound hv hg hj hk ha hm hr hh hΔ hf hd
  have hu := velocity hv hj hk hm hr hh (fun x hx => (hf x hx).2)
  have hf' := hf r hh'
  have hv' := reciprocal_gap hr₀ hh hf'.1 hf'.2 (hd r hh')
  rw [drive, abs_mul, abs_of_pos hk]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hk.le).trans ?_
  rw [abs_div, abs_of_pos (hh.trans_le hf'.1), abs_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div₀ (by positivity) he hh hf'.1)
    (mul_le_mul hv' hu (abs_nonneg _) (by positivity))) hk.le).trans_eq ?_
  unfold driveBound
  field_simp
  ring

def X (w : Wave g k (Ioi t)) (v : Wave j k (Ioi m)) (r : ℝ) :=
  w.u r - v.u r

def Z (w : Wave g k (Ioi t)) (v : Wave j k (Ioi m)) (a r : ℝ) :=
  w.v r - v.v r - offset g v a r

theorem dX (w : Wave g k (Ioi t)) (v : Wave j k (Ioi m))
    (ha : t < a) (hm : m < a) (hr : a ≤ r) :
    HasDerivAt (X w v) (k * Z w v a r / g r + drive g v a r) r := by
  refine ((w.du (ha.trans_le hr)).fun_sub (v.du (hm.trans_le hr))).congr_deriv ?_
  unfold Z drive
  ring

theorem dZ (w : Wave g k (Ioi t)) (v : Wave j k (Ioi m))
    (hg : Speed g t) (hj : Speed j m) (ha : t < a) (hm : m < a) (hr : a ≤ r) :
    HasDerivAt (Z w v a) (-(k * X w v r) / g r - 2 * Z w v a r / r) r := by
  have hr₀ := hg.radius_pos (ha.trans_le hr)
  refine (((w.dv (ha.trans_le hr) hr₀).fun_sub (v.dv (hm.trans_le hr) hr₀)).fun_sub
    (doffset v hg hj ha hm hr)).congr_deriv ?_
  unfold Z X
  ring

/-- Dividing the difference energy by radius completes the square
against the forcing. No bound exponential in k B is needed. -/
theorem difference (hw : Reflecting w a) (hv : Reflecting v a)
    (hg : Speed g t) (hj : Speed j m) (hk : 0 < k) (ha : t < a) (hm : m < a)
    (hab : a ≤ B) (hh : 0 < h) (hΔ : 0 ≤ Δ) (hf : ∀ x ∈ Icc a B, h ≤ g x ∧ h ≤ j x)
    (hd : ∀ x ∈ Icc a B, |x * (g x - j x)| ≤ Δ) :
    |w.u B - v.u B| ≤ driveBound h k * B * Δ ∧
    |w.v B - v.v B| ≤ (driveBound h k * B + k / h ^ 2) * Δ := by
  let C := driveBound h k * Δ
  let F (r : ℝ) := (X w v r ^ 2 + Z w v a r ^ 2) / r - C ^ 2 * r
  have he : AntitoneOn F (Icc a B) := by
    apply anti_of_deriv (convex_Icc a B)
    intro r hr
    have hr₀ := hg.radius_pos (ha.trans_le hr.1)
    have hg₀ := hg.pos (ha.trans_le hr.1)
    have h₀ : Icc a r ⊆ Icc a B := Icc_subset_Icc_right hr.2
    have hu := drive_bound hv hg hj hk ha hm hr.1 hh hΔ
      (fun x hx => hf x (h₀ hx)) (fun x hx => hd x (h₀ hx))
    have hu' : drive g v a r ^ 2 ≤ C ^ 2 := sq_le_sq.mpr (hu.trans (le_abs_self C))
    have hd₀ := (((((dX w v ha hm hr.1).fun_pow 2).fun_add
      ((dZ w v hg hj ha hm hr.1).fun_pow 2)).fun_div (hasDerivAt_id' r)
      hr₀.ne').fun_sub ((hasDerivAt_id' r).const_mul (C ^ 2)))
    have hd₁ : HasDerivAt F ((2 * X w v r * drive g v a r * r - X w v r ^ 2 -
        5 * Z w v a r ^ 2 - C ^ 2 * r ^ 2) / r ^ 2) r := by
      refine hd₀.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
      ring
    refine ⟨_, hd₁, div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
    linarith only [sq_nonneg (X w v r - drive g v a r * r), sq_nonneg (Z w v a r),
      mul_le_mul_of_nonneg_right hu' (sq_nonneg r)]
  have he' := he (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have ha₀ := hg.radius_pos ha
  have hb₀ := ha₀.trans_le hab
  have hC : 0 ≤ C := by unfold C driveBound; positivity
  have h₀ : F a ≤ 0 := by
    have hr : F a = -(C ^ 2 * a) := by
      simp [F, X, Z, hw.1, hv.1, hw.2, hv.2, offset, impulse]
    rw [hr]
    exact neg_nonpos.mpr (by positivity)
  have he₁ : X w v B ^ 2 + Z w v a B ^ 2 ≤ (C * B) ^ 2 := by
    have h' := (div_le_iff₀ hb₀).mp (sub_nonpos.mp (he'.trans h₀))
    linarith
  have hu := abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) he₁)
    (mul_nonneg hC hb₀.le)
  have hv' := abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) he₁)
    (mul_nonneg hC hb₀.le)
  have hη := offset_bound hv hg hj hk ha hm hab hh hΔ hf hd
  rw [X] at hu
  rw [Z] at hv'
  unfold C at hu hv'
  refine ⟨hu.trans_eq (by ring), ?_⟩
  have h' := abs_sub_le (w.v B - v.v B) (offset g v a B) 0
  rw [sub_zero, sub_zero] at h'
  exact h'.trans ((add_le_add hv' hη).trans_eq (by ring))

def comparison (h k B : ℝ) :=
  2 * (k * B) ^ 2 * (driveBound h k * B) +
    2 * (1 + k * B) * (1 / B + driveBound h k * B +
      k * B * (driveBound h k * B + k / h ^ 2))

private theorem abs_sq_sub {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |x ^ 2 - y ^ 2| ≤ 2 * C * |x - y| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (by linarith)) (abs_nonneg _)

theorem compare_energy (hw : Reflecting w a) (hv : Reflecting v a)
    (hg : Speed g t) (hj : Speed j m) (hk : 0 < k) (ha : t < a) (hm : m < a)
    (hab : a ≤ B) (hh : 0 < h) (hΔ : 0 ≤ Δ) (hf : ∀ x ∈ Icc a B, h ≤ g x ∧ h ≤ j x)
    (hd : ∀ x ∈ Icc a B, |x * (g x - j x)| ≤ Δ) :
    |k ^ 2 * w.freeEnergy B - k ^ 2 * v.freeEnergy B| ≤ comparison h k B * Δ := by
  have hb := hg.radius_pos (ha.trans_le hab)
  have hg' := hg.pos (ha.trans_le hab)
  have hj' := hj.pos (hm.trans_le hab)
  obtain ⟨hw₁, hw₂⟩ := hw.component_bounds hg ha hab
  obtain ⟨hv₁, hv₂⟩ := hv.component_bounds hj hm hab
  obtain ⟨hx, hz⟩ := difference hw hv hg hj hk ha hm hab hh hΔ hf hd
  have h₁ : |g B - j B| ≤ Δ / B := by
    rw [le_div_iff₀ hb, mul_comm, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb]
    exact hd B (right_mem_Icc.mpr hab)
  have hh₀ {b x y : ℝ} (h₀ : 0 < b) (h₁ : b ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
      |b * x + k * B * y| ≤ 1 + k * B := by
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos h₀]
      exact (mul_le_of_le_one_right h₀.le hx).trans h₁
    · rw [abs_mul, abs_of_pos (mul_pos hk hb)]
      exact mul_le_of_le_one_right (by positivity) hy
  have h₂ := abs_sq_sub (hh₀ hg' (hg.le (ha.trans_le hab)) hw₁ hw₂)
    (hh₀ hj' (hj.le (hm.trans_le hab)) hv₁ hv₂)
  have h₃ : |g B * w.u B + k * B * w.v B - (j B * v.u B + k * B * v.v B)| ≤
      Δ / B + driveBound h k * B * Δ + k * B * ((driveBound h k * B + k / h ^ 2) * Δ) := by
    rw [show g B * w.u B + k * B * w.v B - (j B * v.u B + k * B * v.v B) =
      (g B - j B) * w.u B + j B * (w.u B - v.u B) + k * B * (w.v B - v.v B) by ring]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hw₁).trans h₁
    · rw [abs_mul, abs_of_pos hj']
      exact (mul_le_of_le_one_left (abs_nonneg _) (hj.le (hm.trans_le hab))).trans hx
    · rw [abs_mul, abs_of_pos (mul_pos hk hb)]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
  rw [show k ^ 2 * w.freeEnergy B - k ^ 2 * v.freeEnergy B =
      (k * B) ^ 2 * (w.u B ^ 2 - v.u B ^ 2) + ((g B * w.u B + k * B * w.v B) ^ 2 -
        (j B * v.u B + k * B * v.v B) ^ 2) by
      unfold Wave.freeEnergy Wave.Y Wave.Z
      field_simp
      ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (k * B))]
  have h₄ := (abs_sq_sub hw₁ hv₁).trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  exact (add_le_add (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity)))).trans_eq
      (by unfold comparison; ring)

end HawkingRadiation.Transfer.Far
