import HawkingRadiation.InnerMass

/-! # Launch the projected row on the compact exterior -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

variable {e : Exterior} {t u k ρ π₀ m q δ x : ℝ} {r : ℝ → ℝ}

/-- The auxiliary q is an affine function of k, large enough to
majorize all fixed constants on the exterior. -/
structure Setup (e : Exterior) (t u k ρ π₀ m q δ : ℝ) (r : ℝ → ℝ) : Prop where
  core : Core e t u r
  wall : 60 ≤ ρ
  limit : ρ ≤ q
  freq : k ∈ Ioc 0 q
  lapse : Floor ρ (1/q) e
  phase : π₀ ∈ Icc 0 q
  small : q*t ≤ 1
  rate : δ ∈ Icc 0 1
  start : u = t * harmonic ρ π₀ e (101/100)
  energy : ρ^4*m^2 ≤ 1
  offset : |m-k*t*π₀| ≤ q^3*t^2 + q*t*δ
  cost : budget u (speed e t r) ≤ q*t

namespace Setup

variable (h : Setup e t u k ρ π₀ m q δ r)
include h

theorem large : 60 ≤ q := h.wall.trans h.limit
theorem pos : 0 < q := h.freq.1.trans_le h.freq.2
theorem one : 1 ≤ q := by linarith only [h.large]
theorem wall_le : 101/100 ≤ ρ := by linarith only [h.wall]
theorem time : t ≤ u := le_mul_of_one_le_right h.core.pos.le (harmonic_start e h.wall h.phase.1)
  |>.trans_eq h.start.symm
theorem cold : t ≤ 1 := h.time.trans h.core.start.2

theorem harmonic_le (hx : x ∈ Icc (101/100) ρ) : |harmonic ρ π₀ e x| ≤ 2*q^2 := by
  have hp := h.pos
  have hu := harmonic_bound π₀ (by positivity) h.lapse hx
  rw [abs_of_nonneg h.phase.1,div_div_eq_mul_div,div_one] at hu
  nlinarith only [hu,h.phase.2,h.one,mul_le_mul_of_nonneg_right h.limit hp.le]

theorem start_le : u ≤ 2*q^2*t := by
  rw [h.start,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (h.harmonic_le (left_mem_Icc.mpr h.wall_le))) h.core.pos.le

theorem initial_bound : |m| ≤ 3*q^2*t := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have ha := h.phase.1
  have hu := abs_sub_le m (k*t*π₀) 0
  rw [sub_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ k*t*π₀)] at hu
  have hi : k*t*π₀ ≤ q*t*q := by gcongr; exact h.freq.2; exact h.phase.2
  linarith only [hu,h.offset,mul_le_mul_of_nonneg_left h.small (show 0 ≤ q^2*t by positivity),
    mul_le_mul_of_nonneg_left (h.rate.2.trans h.one) (show 0 ≤ q*t by positivity),hi]

theorem param_bound (hx : x ∈ Icc (101/100) ρ) : t ≤ t*x^2 ∧ x ≤ q ∧ 1 < x := by
  have hp : 1 < x := by linarith [hx.1]
  exact ⟨le_mul_of_one_le_right h.core.pos.le (one_le_pow₀ hp.le),hx.2.trans h.limit,hp⟩

theorem reciprocal (hx : x ∈ Icc (101/100) ρ) : 1 ≤ q*(e.g x*x^2) := by
  have hp := h.pos
  have hh := h.lapse _ hx
  have hg := (e.speed_bounds (h.param_bound hx).2.2).1
  rw [← div_le_iff₀' hp]
  exact hh.trans (le_mul_of_one_le_right hg.le (one_le_pow₀ (h.param_bound hx).2.2.le))

variable (w : Row e t k ρ m)

theorem launchV (hx : x ∈ Icc (101/100) ρ) : |w.V x| ≤ 5*q^3*t := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have hu := ReferenceWave.varying (F := w.V) (C := 2*q^2*t) hx.2 fun z hz => by
    have hz' := (Icc_subset_Icc_left hx.1) hz
    have hr := (h.param_bound hz').2.2
    have hg := (e.speed_bounds hr).1
    have hz₀ := zero_lt_one.trans hr
    refine ⟨_,w.dV z hr,?_⟩
    rw [abs_neg,abs_div,abs_of_pos (by positivity : 0 < e.g z*z^2),abs_mul,
      abs_of_pos (mul_pos hk ht),div_le_iff₀ (by positivity)]
    have hi : k*t*|w.A z| ≤ q*t*2 := by
      gcongr
      · exact h.freq.2
      exact (w.bound ⟨hr,hz.2⟩ h.energy).1
    linarith only [hi,mul_le_mul_of_nonneg_left (h.reciprocal hz') (mul_pos hp ht).le]
  rw [w.initial.2,abs_sub_comm] at hu
  have hv := abs_sub_le (w.V x) m 0
  rw [sub_zero,sub_zero] at hv
  linarith only [hv,h.initial_bound,hu,
    mul_le_mul_of_nonneg_left (show ρ-x ≤ q by linarith [hx.1,h.limit]) (show 0 ≤ q^2*t by positivity),
    mul_le_mul_of_nonneg_left h.one (show 0 ≤ q^2*t by positivity)]

theorem launchA (hx : x ∈ Icc (101/100) ρ) : |w.A x-1| ≤ 5*q^8*t^2 := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have hu := ReferenceWave.varying (F := w.A) (C := 5*q^7*t^2) hx.2 fun z hz => by
    have hz' := (Icc_subset_Icc_left hx.1) hz
    have hr := (h.param_bound hz').2.2
    have hg := (e.speed_bounds hr).1
    have hz₀ := zero_lt_one.trans hr
    refine ⟨_,w.dA z hr,?_⟩
    rw [abs_div,abs_of_pos hg,abs_mul,abs_of_pos (by positivity : 0 < k*t*z^2),div_le_iff₀ hg]
    have hi : k*t*z^2*|w.V z| ≤ q*t*q^2*(5*q^3*t) := by
      gcongr
      · exact h.freq.2
      · exact hz.2.trans h.limit
      exact h.launchV w hz'
    linarith only [hi,mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp (h.lapse z hz'))
      (show 0 ≤ q^6*t^2 by positivity)]
  rw [w.initial.1,abs_sub_comm] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left (show ρ-x ≤ q by linarith [hx.1,h.limit])
    (show 0 ≤ q^7*t^2 by positivity)]

omit h in
theorem cos_error (x : ℝ) : |cos x-1| ≤ x^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs,sq_abs] at hh
  rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  have he := cos_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [hh,he,sin_sq_add_cos_sq (x/2),sq_nonneg x]

omit h in
theorem sin_error {x : ℝ} (hx : 0 ≤ x) : |sin x-x| ≤ x^2 := by
  have hh := ReferenceWave.varying (F := fun u => sin u-u) (C := x) hx fun z hz => by
    refine ⟨_,(hasDerivAt_sin z).fun_sub (hasDerivAt_id' z),?_⟩
    simpa only [cos_zero,sub_zero,abs_of_nonneg hz.1] using (abs_cos_sub_cos_le z 0).trans
      (by rw [sub_zero,abs_of_nonneg hz.1]; exact hz.2 : |z-0| ≤ x)
  simpa only [sin_zero,sub_zero,sq] using hh

theorem launchA_cos (hx : x ∈ Icc (101/100) ρ) :
    |w.A x - cos (k*(t*harmonic ρ π₀ e x))| ≤ 9*q^8*t^2 := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  let z := k*(t*harmonic ρ π₀ e x)
  have hz : |z| ≤ q*(t*(2*q^2)) := by
    unfold z
    rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos ht]
    gcongr
    · exact h.freq.2
    exact h.harmonic_le hx
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hh
  have hg := cos_error z
  rw [abs_sub_comm] at hg
  change |w.A x-cos z| ≤ _
  linarith only [abs_sub_le (w.A x) 1 (cos z),h.launchA w hx,hh,hg,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 8)) (sq_nonneg t)]

theorem launchV_sin (hx : x ∈ Icc (101/100) ρ) :
    |w.V x - sin (k*(t*harmonic ρ π₀ e x))| ≤ 11*q^11*t^2 + q*t*δ := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have ha := h.phase.1
  let F (z : ℝ) := w.V z-sin (k*(t*harmonic ρ π₀ e z))
  have hu := ReferenceWave.varying (F := F) (C := 9*q^10*t^2) hx.2 fun z hz => by
    have hz' := (Icc_subset_Icc_left hx.1) hz
    have hr := (h.param_bound hz').2.2
    have hg := (e.speed_bounds hr).1
    have hz₀ := zero_lt_one.trans hr
    refine ⟨-(k*t*(w.A z-cos (k*(t*harmonic ρ π₀ e z)))/(e.g z*z^2)),?_,?_⟩
    · apply ((w.dV z hr).fun_sub (((dharmonic e π₀ (by linarith [h.wall]) hr).const_mul t).const_mul k).sin).congr_deriv
      field_simp
      ring
    rw [abs_neg,abs_div,abs_of_pos (by positivity : 0 < e.g z*z^2),abs_mul,
      abs_of_pos (mul_pos hk ht),div_le_iff₀ (by positivity)]
    have hi := mul_le_mul (mul_le_mul_of_nonneg_right h.freq.2 ht.le) (h.launchA_cos w hz')
      (abs_nonneg _) (by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_left (h.reciprocal hz') (show 0 ≤ q^9*t^2 by positivity),
      mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^9*t^2 by positivity)]
  have he : |F ρ| ≤ q^3*t^2 + q*t*δ + q^4*t^2 := by
    rw [show F ρ = m-sin (k*t*π₀) by simp [F,Density.harmonic,w.initial.2,mul_assoc]]
    apply (abs_sub_le _ (k*t*π₀) _).trans (add_le_add h.offset ?_)
    rw [abs_sub_comm]
    have hx' : k*t*π₀ ≤ q*t*q := by gcongr; exact h.freq.2; exact h.phase.2
    exact (sin_error (by positivity)).trans
      ((pow_le_pow_left₀ (by positivity) hx' 2).trans_eq (by ring))
  change |F x| ≤ _
  rw [abs_sub_comm] at hu
  have hw := abs_sub_le (F x) (F ρ) 0
  rw [sub_zero,sub_zero] at hw
  linarith only [hw,hu,he,
    mul_le_mul_of_nonneg_left (show ρ-x ≤ q by linarith [hx.1,h.limit]) (show 0 ≤ q^10*t^2 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 3 ≤ 11)) (sq_nonneg t),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 4 ≤ 11)) (sq_nonneg t)]

end Setup

end HawkingRadiation.Inner
