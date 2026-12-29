import HawkingRadiation.ReferenceWaveInnerKernel

/-! # The 6/A² + 4b/A correction in the inner density

The radial Jacobian and the phase shift are estimated separately
in regular variables. The two error terms have integrals of order t,
including the interval whose left endpoint approaches zero.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

variable {e : Exterior} {k t α δ μ r s N D : ℝ}

def slow (q b u l k : ℝ) :=
  3*q*k^2*(u+k) + 3*k^2*(4*π)*q + l*(u+k) + 2*k*b*k^2

def fast (q b u l k : ℝ) :=
  4*q^2*u^2 + 3*q*(l+k*b)*(u+k) + k*b*(l+k*b)

private theorem local_error {z q b L R U u v p y : ℝ} (hk : 0 < k) (hs : 0 < s) (hs' : s ≤ 1)
    (hz : 0 < z) (hq : 0 < q) (hb : |y| ≤ b) (hL : 0 ≤ L)
    (hR : R ∈ Ioc (1:ℝ) 2) (hr : R-1 ≤ q*z) (hp : |R-1-p*z| ≤ 4*π*q*z*s)
    (hu : |u| ≤ U) (hv : |v| ≤ k) (hv' : |v-k| ≤ k^2*s)
    (hshift : |u-v-k*y*z| ≤ L*z*s) :
    |R^3*u^2-v^2-k^2*(3*p+2*y)*z| ≤
      fast q b U L k*z^2 + slow q b U L k*z*s := by
  have hb' := (abs_nonneg _).trans hb
  have hu' := (abs_nonneg _).trans hu
  have h₀ : |u-v| ≤ (L+k*b)*z := by
    have hh := (abs_sub_abs_le_abs_sub _ _).trans hshift
    rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos hz] at hh
    linarith only [hh,mul_le_of_le_one_right (show 0 ≤ L*z by positivity) hs',
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk.le) hz.le]
  have h₁ : |u^2-k^2| ≤ ((L+k*b)*z+k^2*s)*(U+k) := by
    rw [sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul ((abs_sub_le u v k).trans (add_le_add h₀ hv'))
      ((abs_add_le ..).trans (by rw [abs_of_pos hk]; exact add_le_add_left hu k))
      (abs_nonneg _) (by positivity)
  have h₂ : |(R-1)^2*(R+2)*u^2| ≤ (q*z)^2*4*U^2 := by
    have hr' := hR.1
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hr'.le) hr 2)
      (by linarith [hR.2]) (by positivity) (sq_nonneg _))
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2)
      (sq_nonneg _) (by positivity)
  have h₃ : |3*(R-1)*(u^2-k^2)| ≤ 3*(q*z)*(((L+k*b)*z+k^2*s)*(U+k)) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
      (sub_nonneg.mpr hR.1.le))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) h₁
      (abs_nonneg _) (by positivity)
  have h₄ : |3*k^2*(R-1-p*z)| ≤ 3*k^2*(4*π*q*z*s) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*k^2)]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have h₅ : |(u-v-k*y*z)*(u+v)| ≤ L*z*s*(U+k) := by
    rw [abs_mul]
    exact mul_le_mul hshift ((abs_add_le ..).trans (add_le_add hu hv))
      (abs_nonneg _) (by positivity)
  have h₆ : |k*y*z*(u+v-2*k)| ≤ k*b*z*((L+k*b)*z+2*k^2*s) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hk,abs_of_pos hz,
      show u+v-2*k = (u-v)+2*(v-k) by ring]
    refine mul_le_mul (by gcongr) ((abs_add_le ..).trans (add_le_add h₀ ?_))
      (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [show R^3*u^2-v^2-k^2*(3*p+2*y)*z =
    (R-1)^2*(R+2)*u^2 + 3*(R-1)*(u^2-k^2) + 3*k^2*(R-1-p*z)
      + (u-v-k*y*z)*(u+v) + k*y*z*(u+v-2*k) by ring]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add h₂ h₃)) h₄)) h₅)) h₆).trans_eq ?_)
  unfold fast slow
  ring

def c₂ (α k : ℝ) :=
  4*(1/α)*(5*fast (1/α) (14/α) (coreC α*k) (phaseC α*k^2) k)

def c₁ (α k : ℝ) :=
  4*(1/α)*(5*slow (1/α) (14/α) (coreC α*k) (phaseC α*k^2) k +
    12*π*k^2*(3*(1/α)+2*(14/α)))

def c₀ (α k : ℝ) := 4*(1/α)*k^2*(3*(1/α)+2*(14/α))

theorem drift_bound {A b : ℝ} (ha : 0 < α) (hA : α ≤ A) (hb : |b| ≤ 14/α) (k : ℝ) :
    |drift A b k| ≤ c₀ α k := by
  have hp := ha.trans_le hA
  rw [show drift A b k = 4*(1/A)*k^2*(3*(1/A)+2*b) by
    unfold drift Finite.bMinus Finite.cMinus; ring]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*(1/A)*k^2)]
  have he := one_div_le_one_div_of_le ha hA
  refine mul_le_mul (by gcongr : 4*(1/A)*k^2 ≤ 4*(1/α)*k^2)
    ((abs_add_le ..).trans ?_) (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (by positivity : 0 ≤ 3*(1/A)),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr

theorem near (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
    (hc : k*t ≤ 1/144) (hs : start δ ≤ s) (hs' : s ≤ 1) :
    |w.dissipation δ s - leading (e.A 1) k s - drift (e.A 1) (shift e t δ) k * (t/s)| ≤
      c₂ α k*(t/s)^2 + c₁ α k*t := by
  have ht := h.time
  have hp := h.start_pos.trans_le hs
  have ha := h.positive
  have hx := ha.trans_le h.floor
  have hq := one_div_le_one_div_of_le ha h.floor
  have hl : 0 ≤ phaseC α := by unfold phaseC coreC middleC; positivity
  have hu : 0 ≤ coreC α := by unfold coreC middleC; positivity
  let u := w.B (rad δ s)/s
  let v := sin (k*s)/s
  have hv : |v| ≤ k := by
    rw [show v = _ from rfl,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact abs_sin_le_abs.trans_eq (abs_of_pos (mul_pos hk hp))
  have hv' : |v-k| ≤ k^2*s := by
    rw [show v-k = (sin (k*s)-k*s)/s by unfold v; field_simp,abs_div,abs_of_pos hp,
      div_le_iff₀ hp]
    exact (Outer.sin_linear (mul_pos hk hp).le).trans_eq (by ring)
  have hu' : |u| ≤ coreC α*k := by
    unfold u
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact w.core_linear h hk hc hs
  have hshift : |u-v-k*shift e t δ*(t/s)| ≤ phaseC α*k^2*(t/s)*s := by
    rw [show u-v-k*shift e t δ*(t/s) =
        (w.B (rad δ s)-sin (k*s)-k*t*shift e t δ)/s by unfold u v; ring,
      abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (w.shifted_phase h hk hc hs).trans_eq (by field_simp)
  have hr := radius h hs
  have hh := local_error hk hp hs' (div_pos ht hp) (one_div_pos.mpr ha)
    h.shift_bound (mul_nonneg hl (sq_nonneg k)) (h.region hs) hr.1 hr.2 hu' hv hv' hshift
  have hw := W_scaled hp
  have h₁ := mul_le_mul hw.2.1 hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
  conv_lhs at h₁ => lhs; rw [← abs_of_nonneg hw.1]
  rw [← abs_mul] at h₁
  have h₂ := mul_le_mul hw.2.2 (drift_bound ha h.floor h.shift_bound k)
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (div_pos ht hp).le
  conv_lhs at h₃ => rhs; rw [← abs_of_pos (div_pos ht hp)]
  rw [← abs_mul] at h₃
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
    h₁ (abs_nonneg _) (by positivity)
  conv_lhs at h₄ => lhs; rw [← abs_of_nonneg (by positivity : 0 ≤ 4*(1/e.A 1))]
  rw [← abs_mul] at h₄
  have he := (abs_add_le ..).trans (add_le_add h₄ h₃)
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · congr 1
    unfold u v AtCut.dissipation leading drift Finite.bMinus Finite.cMinus
    field_simp
    ring
  · unfold c₂ c₁ c₀
    field_simp
    ring

end HawkingRadiation.ReferenceWave.Inner
