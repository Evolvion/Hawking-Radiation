import HawkingRadiation.LayerCurve
import HawkingRadiation.Minimum

/-! # Exact layer with a finite-temperature charged core

The charged core is specified by its two horizon radii 1 and 1 − δ. The
auxiliary charge runs from its core value down to zero, in increasing
physical radius. We use both endpoints, before any smooth approximation.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace HawkingRadiation.Layer

open Support

variable {l c δ : ℝ}

def ci (δ : ℝ) : ℝ := (1-δ)/(2-δ)^2

def L (l δ c : ℝ) : ℝ :=
  (2-δ) * exp (K l c + l*G l c - (K l (ci δ) + l*G l (ci δ)))

def radius (l δ c : ℝ) : ℝ := X l c * L l δ c

def lapse (l c : ℝ) : ℝ := exp (-G l c)

def Q (l c : ℝ) : ℝ := c / (X l c)^2

def f (l c : ℝ) : ℝ := 1 - 1 / X l c + Q l c

def RN (δ r : ℝ) : ℝ := (1 - 1/r)*(1 - (1-δ)/r)

theorem ci_mem (hδ : δ ∈ Icc (0 : ℝ) (1/4)) : ci δ ∈ Ioc (0 : ℝ) (1/4) := by
  have h₀ : 0 < 2-δ := by linarith [hδ.2]
  unfold ci
  exact ⟨div_pos (by linarith [hδ.2]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg δ])⟩

theorem L_pos (l c : ℝ) (hδ : δ < 2) : 0 < L l δ c :=
  mul_pos (sub_pos.mpr hδ) (exp_pos _)

theorem radius_pos (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hδ : δ < 2)
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : 0 < radius l δ c :=
  mul_pos (by linarith [(X_mem hl hc).1]) (L_pos l c hδ)

theorem Q_nonneg (l : ℝ) (hc : 0 ≤ c) : 0 ≤ Q l c := div_nonneg hc (sq_nonneg _)

theorem f_gt_half (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : 1/2 < f l c := by
  have h : 1 / X l c < 1/2 := by
    have hx := (X_mem hl hc).1
    exact (div_lt_iff₀ (by linarith : 0 < X l c)).mpr (by linarith)
  unfold f
  linarith only [h, Q_nonneg l hc.1]

theorem dL (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (δ : ℝ)
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    HasDerivAt (L l δ) (L l δ c * (N (X l c) c / D (X l c) c)) c := by
  have h := ((hasDerivAt_K hl hc).add ((hasDerivAt_G hl hc).const_mul l)).sub_const
    (K l (ci δ)+l*G l (ci δ))
  have hk : kappa l c + l*(1 / D (X l c) c) = N (X l c) c / D (X l c) c := by
    unfold kappa
    ring
  rw [hk] at h
  convert h.exp.const_mul (2-δ) using 1
  · rfl
  simp only [L, Pi.add_apply]
  ring

theorem dlapse (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    HasDerivAt (lapse l) (-lapse l c / D (X l c) c) c := by
  convert (hasDerivAt_G hl hc).neg.exp using 1
  · rfl
  simp only [lapse, Pi.neg_apply]
  ring

theorem dradius (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (δ : ℝ)
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    HasDerivWithinAt (radius l δ) (radius l δ c * rate l c) (Icc (0 : ℝ) (1/4)) c := by
  have hx : 0 < X l c := by linarith [(X_mem hl hc).1]
  convert (hasDerivWithinAt_X hl hc).mul (dL hl δ hc).hasDerivWithinAt using 1
  · rfl
  unfold radius rate
  field_simp

theorem radius_strictAnti (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hδ : δ < 2) :
    StrictAntiOn (radius l δ) (Icc (0 : ℝ) (1/4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ hc => (dradius hl δ hc).continuousWithinAt
  · intro c hc
    have hc' := interior_subset hc
    rw [((dradius hl δ hc').hasDerivAt (mem_interior_iff_mem_nhds.mp hc)).deriv]
    exact mul_neg_of_pos_of_neg (radius_pos hl hδ hc') (rate_neg hl hc')

@[simp] theorem L_core (l δ : ℝ) : L l δ (ci δ) = 2-δ := by simp [L]

theorem layer_location (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hδ : δ ∈ Icc (0 : ℝ) (1/4)) (hc : c ∈ Icc 0 (ci δ)) :
    radius l δ c ∈ Ioo (4 : ℝ) 6 := by
  have hi := ci_mem hδ
  have hi' : ci δ ∈ Icc (0 : ℝ) (1/4) := ⟨hi.1.le, hi.2⟩
  have hc' : c ∈ Icc (0 : ℝ) (1/4) := ⟨hc.1, hc.2.trans hi.2⟩
  have hδ' : δ < 2 := by linarith [hδ.2]
  have h₀ : (0:ℝ) ∈ Icc (0 : ℝ) (1/4) := by constructor <;> norm_num
  have ha := (radius_strictAnti hl hδ').antitoneOn
  constructor
  · apply lt_of_lt_of_le _ (ha hc' hi' hc.2)
    rw [radius, L_core]
    nlinarith only [(X_mem hl hi').1, hδ.2,
      mul_nonneg (sub_nonneg.mpr (X_mem hl hi').1.le) (sub_nonneg.mpr hδ.2)]
  · apply lt_of_le_of_lt (ha h₀ hc' hc.1)
    have hK := (K_bounds hl hi.1.le).1
    have hG := (G_bounds hl hi.1.le).1
    have hL : L l δ 0 ≤ 2 := by
      have h : 0 ≤ l * G l (ci δ) := mul_nonneg (by linarith [hl.1]) (by linarith [hi.1])
      unfold L
      simp only [K_zero, G_zero, mul_zero, add_zero, zero_sub]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hδ'.le)
        (exp_le_one_iff.mpr (by linarith [hi.1]))).trans (sub_le_self _ hδ.1)
    unfold radius
    have hx : 0 < X l 0 := by linarith [(X_mem hl h₀).1]
    linarith only [mul_le_mul_of_nonneg_left hL hx.le, (X_mem hl h₀).2]

theorem core_join (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hδ : δ ∈ Icc (0 : ℝ) (1/4)) :
    let r := radius l δ (ci δ)
    f l (ci δ) = RN δ r ∧ r^2 * Q l (ci δ) = 1-δ := by
  have hd : 0 < 2-δ := by linarith [hδ.2]
  have hi : ci δ ∈ Icc (0 : ℝ) (1/4) := ⟨(ci_mem hδ).1.le, (ci_mem hδ).2⟩
  have hx : 0 < X l (ci δ) := by linarith [(X_mem hl hi).1]
  simp only [radius, L_core, f, Q, RN]
  generalize X l (ci δ) = x at hx ⊢
  unfold ci
  constructor <;> field_simp
  ring

theorem vacuum_join (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hδ : δ < 2) :
    f l 0 = 1 - L l δ 0 / radius l δ 0 ∧ Q l 0 = 0 ∧ lapse l 0 = 1 := by
  have hx : 0 < X l 0 := by
    linarith [(X_mem hl (show (0:ℝ) ∈ Icc (0:ℝ) (1/4) by constructor <;> norm_num)).1]
  have hL := L_pos l 0 hδ
  simp only [f, radius, Q, lapse, G_zero, neg_zero, exp_zero, zero_div, add_zero, and_self,
    and_true]
  field_simp

@[simp] theorem ci_zero : ci 0 = 1/4 := by norm_num [ci]

theorem dci_zero : HasDerivAt ci 0 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  convert (h.const_sub 1).div ((h.const_sub 2).fun_pow 2) (by norm_num) using 1
  · rfl
  norm_num

def innerA (l δ : ℝ) := lapse l (ci δ)

def outerMass (l δ : ℝ) := L l δ 0

def temperature (l δ : ℝ) := δ * innerA l δ

@[simp] theorem innerA_zero (l : ℝ) : innerA l 0 = core l := by
  rw [innerA, ci_zero, core, lapse]

@[simp] theorem outerMass_zero (l : ℝ) : outerMass l 0 = mass l := by
  simp only [outerMass, L, K_zero, G_zero, ci_zero, mass, sub_zero, mul_zero, add_zero, zero_sub]
  rw [neg_add, sub_eq_add_neg]

theorem dinnerA_zero (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    HasDerivAt (innerA l) 0 0 := by
  have hc : ci 0 ∈ Icc (0 : ℝ) (1/4) := by rw [ci_zero]; constructor <;> norm_num
  have h := (dlapse hl hc).comp (0:ℝ) dci_zero
  rw [mul_zero] at h
  exact h

theorem douterMass_zero (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    HasDerivAt (outerMass l) (-mass l/2) 0 := by
  have hc : ci 0 ∈ Icc (0 : ℝ) (1/4) := by rw [ci_zero]; constructor <;> norm_num
  have h := ((hasDerivAt_K hl hc).add ((hasDerivAt_G hl hc).const_mul l)).comp (0:ℝ) dci_zero
  rw [mul_zero] at h
  convert ((hasDerivAt_id' (0:ℝ)).const_sub 2).mul
    (h.const_sub (K l 0 + l * G l 0)).exp using 1
  · rfl
  simp only [mass, Function.comp_apply, Pi.add_apply, K_zero, G_zero, mul_zero, add_zero,
    ci_zero, neg_add, sub_eq_add_neg]
  ring_nf

theorem cold_limits (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    Tendsto (innerA l) (𝓝 0) (𝓝 (core l)) ∧
    Tendsto (outerMass l) (𝓝 0) (𝓝 (mass l)) ∧
    Tendsto (temperature l) (𝓝 0) (𝓝 0) := by
  have ha := (dinnerA_zero hl).continuousAt.tendsto
  have hm := (douterMass_zero hl).continuousAt.tendsto
  rw [innerA_zero] at ha
  rw [outerMass_zero] at hm
  refine ⟨ha, hm, ?_⟩
  simpa only [temperature, id_eq, zero_mul] using! (tendsto_id (α := ℝ) (x := 𝓝 0)).mul ha

end HawkingRadiation.Layer
