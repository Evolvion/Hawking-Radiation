import HawkingRadiation.TransferTail

/-!
# Resolvent wall and transmission

For outgoing ψ and ingoing φ, the weighted Wronskian Fφ+Bφ_y/k is
independent of the choice of wall. It determines the unit-incident
transmission and can be estimated by the real transfer contraction.
-/

open Filter Set Complex
open scoped Topology ComplexConjugate
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a b t r : ℝ}

namespace Solution

variable (P Q : Solution g k (Ioi t))

def F (a : ℝ) : ℂ := -((k * a ^ 2 : ℝ) : ℂ) * P.velocity a
def B (a : ℝ) : ℂ := ((k * a ^ 2 : ℝ) : ℂ) * P.field a
def M (a : ℝ) : ℂ := P.B a / P.F a
def N (a : ℝ) : ℝ := 1 / normSq (P.F a)
def σ (a : ℝ) : ℝ := 1 + normSq (P.M a) + 2 * (t / a) ^ 2 * (P.M a).im

/-- Outgoing solution first, ingoing solution second. -/
def W (a : ℝ) : ℂ := P.F a * Q.field a + P.B a * Q.velocity a

theorem W_components (a : ℝ) :
    (P.W Q a).re = k * (P.re.wronskian Q.re a - P.im.wronskian Q.im a) ∧
    (P.W Q a).im = k * (P.re.wronskian Q.im a + P.im.wronskian Q.re a) := by
  simp only [W, F, B, field, velocity, Wave.wronskian, mul_re, mul_im, add_re, add_im,
    neg_re, neg_im, ofReal_re, ofReal_im]
  constructor <;> ring

theorem W_eq (ht : 0 ≤ t) (ha : t < a) (hb : t < b) : P.W Q a = P.W Q b := by
  have hw (u v : Wave g k (Ioi t)) :=
    u.wronskian_eq v (convex_Ioi t) (Ioi_subset_Ioi ht) ha hb
  apply Complex.ext
  · rw [(P.W_components Q a).1, (P.W_components Q b).1, hw P.re Q.re, hw P.im Q.im]
  · rw [(P.W_components Q a).2, (P.W_components Q b).2, hw P.re Q.im, hw P.im Q.re]

/-- Incoming amplitude in the outgoing/conjugate-outgoing basis. -/
def incident (a : ℝ) : ℂ := I * P.W Q a / (2 * k : ℂ)

def transmission (a : ℝ) : ℝ := t ^ 2 / normSq (P.incident Q a)
def D (a : ℝ) : ℝ := P.transmission Q a / (4 * t ^ 2 * k ^ 2)

theorem D_eq (ht : 0 < t) (hk : 0 < k) (a : ℝ) :
    P.D Q a = 1 / normSq (P.W Q a) := by
  rw [D, transmission, incident, normSq_div, normSq_mul, normSq_I, one_mul, normSq_mul,
    normSq_ofReal, show normSq 2 = 4 by norm_num [normSq_apply]]
  rw [div_div_eq_mul_div]
  field_simp

theorem D_wall_independent (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hb : t < b) :
    P.D Q a = P.D Q b := by
  rw [P.D_eq Q ht hk, P.D_eq Q ht hk, P.W_eq Q ht.le ha hb]

end Solution

/-- Squared Euclidean norm of the complex row (f,b) after real transfer. -/
def rowNorm (f b z w : ℂ) : ℝ :=
  (f.re * z.re + b.re * w.re) ^ 2 + (f.re * z.im + b.re * w.im) ^ 2 +
  ((f.im * z.re + b.im * w.re) ^ 2 + (f.im * z.im + b.im * w.im) ^ 2)

theorem normSq_identity (f b z w : ℂ) :
    normSq (f * z + b * w) = rowNorm f b z w - 2 * wedge f b * wedge z w := by
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, rowNorm, wedge]
  ring

theorem normSq_flux (f b z w : ℂ) :
    normSq (f * z + b * w) - normSq (conj f * z + conj b * w) =
      -4 * wedge f b * wedge z w := by
  rw [normSq_identity, normSq_identity]
  simp only [rowNorm, wedge, conj_re, conj_im]
  ring

theorem Contractive.row_bound {z w : ℂ} (h : Contractive z w) (f b : ℂ) :
    rowNorm f b z w ≤ normSq f + normSq b := by
  unfold rowNorm
  rw [normSq_apply, normSq_apply]
  nlinarith only [h.dual f.re b.re, h.dual f.im b.im]

namespace Outgoing

variable {P Q : Solution g k (Ioi t)}

theorem row_det (ho : Outgoing P) (ht : 0 ≤ t) (ha : t < a) :
    wedge (P.F a) (P.B a) = (k * a) ^ 2 := by
  have he := ho.area ht ha
  unfold wedge at he
  simp only [wedge, Solution.F, Solution.B, mul_re, mul_im, neg_re, neg_im, ofReal_re, ofReal_im]
  linear_combination k ^ 2 * a ^ 2 * he

theorem F_ne_zero (ho : Outgoing P) (ht : 0 ≤ t) (hk : 0 < k) (ha : t < a) :
    P.F a ≠ 0 := by
  intro h
  have he := ho.row_det ht ha
  rw [h] at he
  have ha₀ := ht.trans_lt ha
  exact (pow_pos (mul_pos hk ha₀) 2).ne (by simpa [wedge] using he)

theorem N_pos (ho : Outgoing P) (ht : 0 ≤ t) (hk : 0 < k) (ha : t < a) :
    0 < P.N a := one_div_pos.mpr (normSq_pos.mpr (ho.F_ne_zero ht hk ha))

theorem M_im (ho : Outgoing P) (ht : 0 ≤ t) (ha : t < a) :
    (P.M a).im = (k * a) ^ 2 * P.N a := by
  rw [Solution.M, Complex.div_im, ← ho.row_det ht ha, Solution.N, wedge]
  ring

/-- Verification of the scattering normalization for any expansion
in the basis (conj ψ, ψ). -/
theorem incident_eq (ho : Outgoing P) (ht : 0 ≤ t) (hk : 0 < k) (ha : t < a)
    {α β : ℂ} (hu : Q.field a = α * conj (P.field a) + β * P.field a)
    (hv : Q.velocity a = α * conj (P.velocity a) + β * P.velocity a) :
    P.incident Q a = α := by
  have hflux : ((a : ℂ) ^ 2) *
      (P.field a * conj (P.velocity a) - P.velocity a * conj (P.field a)) = -2 * I := by
    have he := ho.area ht ha
    unfold wedge at he
    rw [← ofReal_pow]
    apply Complex.ext
    · simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im,
        neg_re, neg_im, I_re, I_im, re_ofNat, im_ofNat]
      ring
    · simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, ofReal_re, ofReal_im,
        neg_re, neg_im, I_re, I_im, re_ofNat, im_ofNat]
      linear_combination -2 * he
  rw [Solution.incident, div_eq_iff (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hk.ne')),
    Solution.W, Solution.F, Solution.B, hu, hv, ofReal_mul, ofReal_pow]
  linear_combination I * k * α * hflux - 2 * k * α * I_sq

theorem wall_flux (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (ha : t < a) :
    normSq (P.W Q a) - normSq (conj (P.F a) * Q.field a + conj (P.B a) * Q.velocity a) =
      4 * t ^ 2 * k ^ 2 := by
  have ha₀ := ht.trans ha
  rw [Solution.W, normSq_flux, ho.row_det ht.le ha, hi.area ht ha]
  field_simp

theorem W_pos (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k) (ha : t < a) :
    0 < normSq (P.W Q a) := by
  have he := ho.wall_flux hi ht ha
  exact lt_of_lt_of_le (by positivity : 0 < 4 * t ^ 2 * k ^ 2)
    (he.symm.trans_le (sub_le_self _ (normSq_nonneg _)))

theorem transmission_bounds (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) : P.transmission Q a ∈ Ioc (0 : ℝ) 1 := by
  have hW := ho.W_pos hi ht hk ha
  have hD := P.D_eq Q ht hk a
  unfold Solution.D at hD
  rw [div_eq_iff (by positivity)] at hD
  rw [hD, one_div, inv_mul_eq_div]
  exact ⟨by positivity, (div_le_one hW).mpr
    ((ho.wall_flux hi ht ha).symm.trans_le (sub_le_self _ (normSq_nonneg _)))⟩

theorem inverse_spectrum (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) :
    (P.D Q a)⁻¹ = rowNorm (P.F a) (P.B a) (Q.field a) (Q.velocity a) + 2 * k ^ 2 * t ^ 2 := by
  have ha₀ := ht.trans ha
  rw [P.D_eq Q ht hk a, one_div, inv_inv, Solution.W, normSq_identity, ho.row_det ht.le ha,
    hi.area ht ha]
  field_simp
  ring

theorem wall_eq (ho : Outgoing P) (ht : 0 < t) (hk : 0 < k) (ha : t < a) (Q : Solution g k (Ioi t)) :
    P.D Q a = P.N a / normSq (Q.field a + P.M a * Q.velocity a) := by
  have hf := ho.F_ne_zero ht.le hk ha
  have hw : P.W Q a = P.F a * (Q.field a + P.M a * Q.velocity a) := by
    rw [Solution.W, Solution.M, mul_add, ← mul_assoc, mul_div_cancel₀ _ hf]
  rw [P.D_eq Q ht hk, hw, normSq_mul, Solution.N, div_mul_eq_div_div]

/-- The lower wall estimate in the spherical transfer formula. -/
theorem wall_bound (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) : P.N a / P.σ a ≤ P.D Q a := by
  have hf := ho.F_ne_zero ht.le hk ha
  have hw : 0 < normSq (Q.field a + P.M a * Q.velocity a) := by
    apply normSq_pos.mpr
    intro hz
    have he : P.W Q a = 0 := by
      rw [Solution.W]
      unfold Solution.M at hz
      field_simp at hz
      linear_combination hz
    exact (normSq_pos.mp (ho.W_pos hi ht hk ha)) he
  have hz : normSq (Q.field a + P.M a * Q.velocity a) ≤ P.σ a := by
    have hl := (hi.contracts ht ha).row_bound 1 (P.M a)
    rw [map_one] at hl
    have e := normSq_identity 1 (P.M a) (Q.field a) (Q.velocity a)
    rw [one_mul, hi.area ht ha, show wedge 1 (P.M a) = (P.M a).im by simp [wedge]] at e
    unfold Solution.σ
    linarith
  rw [ho.wall_eq ht hk ha]
  exact div_le_div_of_nonneg_left (ho.N_pos ht.le hk ha).le hw hz

end Outgoing

end HawkingRadiation.Transfer
