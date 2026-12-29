import HawkingRadiation.SignStepBound

/-! # A posteriori matching at the endpoint spike -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k ε δ η θ : ℝ} {C T Y U : Vec}

/-- Computed first variation of the matching product. -/
def variation (C T Y U : Vec) : ℂ := dot T Y + dot C U

/-- This error specification is invariant under two independent constant
unit phases of the numerical waves. -/
def Match (k : ℝ) (P G : ℂ) (e d : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z * W k - P‖ ≤ e ∧
    |spectral k / factor k - signed (z * W k) G| ≤ d

private theorem matching_base (hk : 0 < k) {a b : ℂ} (hb : ‖b‖ = 1)
    (hc : N (a • actualC k radius - C) ≤ ε) (hy : N (b • actualY k radius - Y) ≤ η) :
    ‖a*b*W k-dot C Y‖ ≤ 2*ε + N C*η := by
  have he : a*b*W k = dot (a • actualC k radius) (b • actualY k radius) := by
    rw [dot_lmul,dot_rmul,dot_actual _ radius_gt,mul_assoc]
  rw [he,← sub_add_sub_cancel _ (dot C (b • actualY k radius)),← dot_lsub,← dot_rsub]
  refine (norm_add_le ..).trans (add_le_add ((dot_le ..).trans ?_) ((dot_le ..).trans ?_))
  · rw [N_mul,hb,one_mul,mul_comm (2:ℝ)]
    exact mul_le_mul hc (actualY_bound hk radius_gt) (N_nonneg _) ((N_nonneg _).trans hc)
  exact mul_le_mul_of_nonneg_left hy (N_nonneg _)

private theorem matching_left {a b : ℂ} (ha : ‖a‖ = 1)
    (hc : N (a • actualC k radius - C) ≤ ε)
    (hu : |leftMoment k radius-signed (b*W k) (dot (actualC k radius) U)| ≤ θ) :
    |leftMoment k radius-signed (a*b*W k) (dot C U)| ≤ θ+ε*N U := by
  rw [← signed_phase ha,← mul_assoc,← dot_lmul] at hu
  refine (abs_sub_le ..).trans (add_le_add hu ((signed_change ..).trans ?_))
  rw [← dot_lsub]
  exact (dot_le ..).trans (mul_le_mul_of_nonneg_right hc (N_nonneg _))

private theorem matching_right {a b : ℂ} (hb : ‖b‖ = 1)
    (ht : |rightMoment k radius-signed (a*W k) (dot T (actualY k radius))| ≤ δ)
    (hy : N (b • actualY k radius - Y) ≤ η) :
    |rightMoment k radius-signed (a*b*W k) (dot T Y)| ≤ δ+N T*η := by
  rw [← signed_phase hb,← mul_assoc,mul_comm b a,← dot_rmul] at ht
  refine (abs_sub_le ..).trans (add_le_add ht ((signed_change ..).trans ?_))
  rw [← dot_rsub]
  exact (dot_le ..).trans (mul_le_mul_of_nonneg_left hy (N_nonneg _))

/-- The perturbed row and column need not come from a differentiable
family of scattering problems. Only their two pairing bounds enter. -/
theorem match_of_pair (hk : 0 < k) (ho : OuterApprox k radius C T ε δ)
    (hi : InnerApprox k Y U η θ) :
    Match k (dot C Y) (variation C T Y U) (2*ε+N C*η) (δ+N T*η+(θ+ε*N U)) := by
  obtain ⟨a,ha,hc,ht⟩ := ho
  obtain ⟨b,hb,hy,hu⟩ := hi
  refine ⟨a*b,by rw [norm_mul,ha,hb,mul_one],matching_base hk hb hc hy,?_⟩
  have hr := matching_right hb ht hy
  have hl := matching_left ha hc hu
  rw [variation,signed_add,← sub_add_cancel (spectral k / factor k) (leftMoment k radius),
    add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hr hl)

namespace Match

variable {P G Q L : ℂ} {e d m B : ℝ}

theorem mono (h : Match k P G e d) (he : e ≤ ε) (hd : d ≤ δ) : Match k P G ε δ := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  exact ⟨z,hz,h₁.trans he,h₂.trans hd⟩

/-- Optional extra error from rounding and truncating the two products. -/
theorem recenter (h : Match k P G e d) (hp : ‖P-Q‖ ≤ ε) (hg : ‖G-L‖ ≤ δ) :
    Match k Q L (e+ε) (d+δ) := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  refine ⟨z,hz,?_,
    (abs_sub_le ..).trans (add_le_add h₂ ((signed_change ..).trans hg))⟩
  rw [← sub_add_sub_cancel _ P]
  exact (norm_add_le ..).trans (add_le_add h₁ hp)

theorem lower (h : Match k P G e d) (hp : m+e ≤ ‖P‖) : m ≤ ‖W k‖ := by
  obtain ⟨z,hz,h₁,_⟩ := h
  have ht := norm_le_norm_sub_add P (z*W k)
  rw [norm_sub_rev,norm_mul,hz,one_mul] at ht
  linarith


theorem spectral_bound (h : Match k P G e d) (hk : 0 < k) (hm : 0 < m)
    (hp : m+e ≤ ‖P‖) (hg : ‖G‖ ≤ B) :
    |spectral k-weight k * projected P G| ≤ weight k * (2*d/m^3 + 6*e*B/m^4) := by
  have hw := h.lower hp
  obtain ⟨z,hz,h₁,h₂⟩ := h
  have he := (norm_nonneg _).trans h₁
  have hd := (abs_nonneg _).trans h₂
  have ht : m ≤ ‖z*W k‖ := by rwa [norm_mul,hz,one_mul]
  have h₃ : m ≤ ‖P‖ := (le_add_of_nonneg_right he).trans hp
  have hf : factor k ≤ weight k * (2/m^3) := by
    rw [factor,mul_comm (2:ℝ),mul_div_assoc]
    have h₄ := weight_pos hk
    gcongr
  have hi : factor k * signed (z*W k) G = weight k * projected (z*W k) G := by
    unfold factor signed
    rw [norm_mul,hz,one_mul]
    have hn := hm.trans_le hw
    field_simp
  rw [mul_add]
  refine (abs_sub_le _ (weight k * projected (z*W k) G) _).trans (add_le_add ?_ ?_)
  · rw [← hi]
    have hv := mul_le_mul hf h₂ (abs_nonneg _) (mul_nonneg (weight_pos hk).le
      (div_nonneg (by norm_num) (by positivity)))
    rw [← abs_of_pos (factor_pos hk),← abs_mul,abs_of_pos (factor_pos hk),mul_sub,mul_div_cancel₀ _ (factor_pos hk).ne'] at hv
    exact hv.trans_eq (by ring)
  rw [← mul_sub,abs_mul,abs_of_pos (weight_pos hk)]
  refine mul_le_mul_of_nonneg_left ((projected_gap_W hm ht h₃ G).trans ?_) (weight_pos hk).le
  gcongr

/-- In the zero-residual case this is the exact matching formula. -/
theorem exact_value (h : Match k P G 0 0) (hk : 0 < k) :
    spectral k = weight k * (-2 * (conj P * G).re / ‖P‖^4) := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  obtain rfl := sub_eq_zero.mp (norm_eq_zero.mp (h₁.antisymm (norm_nonneg _)))
  have he := sub_eq_zero.mp (abs_eq_zero.mp (h₂.antisymm (abs_nonneg _)))
  rw [← projected_eq,(div_eq_iff (factor_pos hk).ne').mp he,signed,norm_mul,hz,one_mul,factor]
  have hn := norm_pos_iff.mpr (W_ne hk)
  field_simp

end Match

end HawkingRadiation.Response.Endpoint
