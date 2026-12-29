import HawkingRadiation.SignMoment

/-! # The projected outgoing variation, including an arbitrary phase rate -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k r d x : ℝ} {R : ℝ → ℝ} {T : ℝ → Vec} {C e : Vec} {z : ℂ}

/-- For R = R(x), the homogeneous radial equation in parameter x. -/
def outRhs (k r d : ℝ) (u : Vec) : Vec :=
  (d*rate k r) • J u + (2*d/r) • D u

/-- The extra phase rate is free because its contribution to the signed
pairing is zero. It removes the divergent far-end phase from the tangent. -/
def outSource (σ φ : ℝ) (u : Vec) : Vec :=
  σ • J u - (Complex.I * φ) • u

def outResidual (k : ℝ) (R : ℝ → ℝ) (T : ℝ → Vec) (z : ℂ) (x : ℝ) : ℝ :=
  rightMoment k (R x) - signed (z*W k) (dot (T x) (actualY k (R x)))

theorem out_actual_deriv (k : ℝ) (hR : HasDerivAt R d x) (hr : 1 < R x) :
    HasDerivAt (actualC k ∘ R) (outRhs k (R x) d (actualC k (R x))) x := by
  refine ((actualC_deriv k hr).scomp x hR).congr_deriv ?_
  rw [outRhs,smul_add,smul_smul,smul_smul,← mul_div_assoc,mul_comm d (2:ℝ)]

theorem in_actual_deriv (k : ℝ) (hR : HasDerivAt R d x) (hr : 1 < R x) :
    HasDerivAt (actualY k ∘ R)
      ((d*rate k (R x)) • J (actualY k (R x)) - (2*d/R x) • D (actualY k (R x))) x := by
  refine ((actualY_deriv k hr).scomp x hR).congr_deriv ?_
  rw [smul_sub,smul_smul,smul_smul,← mul_div_assoc,mul_comm d (2:ℝ)]

theorem outSource_sub (σ φ : ℝ) (u v : Vec) :
    outSource σ φ (u-v) = outSource σ φ u - outSource σ φ v := by
  have he : J (u-v) = J u-J v := by ext1 <;> simp [J,sub_eq_add_neg,add_comm]
  rw [outSource,he,smul_sub,smul_sub,outSource,outSource]
  abel

theorem outSource_bound (σ φ : ℝ) (u : Vec) :
    N (outSource σ φ u) ≤ (|σ|+|φ|) * N u := by
  refine (N_sub ..).trans_eq ?_
  rw [N_smul,N_J,N_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,add_mul]

private theorem outSource_pair (σ φ : ℝ) (u v : Vec) (z : ℂ) :
    dot (outSource σ φ (z • u)) v =
      z * ((-σ:ℂ) * dot u (J v)) - Complex.I * φ * (z * dot u v) := by
  simp only [dot,outSource,J,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Complex.real_smul,smul_eq_mul]
  ring

private theorem right_deriv (hR : HasDerivAt R d x) (hr : radius < R x)
    (hk : 0 < k) (hz : ‖z‖ = 1) (φ : ℝ) :
    HasDerivAt (rightMoment k ∘ R)
      (signed (z*W k) (dot (outSource (d*coupling k (R x)) φ (z • actualC k (R x)))
        (actualY k (R x)))) x := by
  refine ((rightMoment_deriv hk hr).scomp x hR).congr_deriv ?_
  rw [outSource_pair,dot_actual k (radius_gt.trans hr),signed_sub,signed_imag,sub_zero,
    signed_phase hz,drive,signed_rmul,smul_eq_mul]
  push_cast
  rw [← Complex.ofReal_mul,← Complex.ofReal_neg,signed_rmul]
  ring

private theorem out_pair (ρ δ σ φ : ℝ) (C T Y e : Vec) :
    dot (ρ • J T + δ • D T + outSource σ φ C + e) Y + dot T (ρ • J Y - δ • D Y) =
      dot (outSource σ φ C + e) Y := by
  simp only [dot,J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Complex.real_smul]
  ring

theorem outResidual_deriv {φ : ℝ} (hR : HasDerivAt R d x) (hr : radius < R x)
    (hk : 0 < k) (hz : ‖z‖ = 1)
    (hT : HasDerivAt T (outRhs k (R x) d (T x) + outSource (d*coupling k (R x)) φ C + e) x) :
    ∃ b : ℝ, HasDerivAt (outResidual k R T z) b x ∧
      |b| ≤ ((|d*coupling k (R x)|+|φ|) * N (z • actualC k (R x)-C) + N e) *
        N (actualY k (R x)) := by
  have h := (right_deriv hR hr hk hz φ).fun_sub
    (signed_deriv (z*W k) (dot_deriv hT (in_actual_deriv k hR (radius_gt.trans hr))))
  simp only [Function.comp_apply,outRhs,out_pair] at h
  refine ⟨_,h,?_⟩
  rw [← signed_sub,← dot_lsub,← sub_sub,← outSource_sub]
  exact (signed_bound ..).trans ((dot_le ..).trans (mul_le_mul_of_nonneg_right
    ((N_sub ..).trans (add_le_add_left (outSource_bound ..) _)) (N_nonneg _)))

theorem outResidual_cont {s : Set ℝ} (hk : 0 < k) (hR : ContinuousOn R s)
    (hr : ∀ x ∈ s, 1 < R x) (hT : ContinuousOn T s) (z : ℂ) :
    ContinuousOn (outResidual k R T z) s := by
  have hY : ContinuousOn (actualY k ∘ R) s := fun x hx =>
    (actualY_deriv k (hr x hx)).continuousAt.comp_continuousWithinAt (hR x hx)
  have hc : ContinuousOn (rightMoment k ∘ R) s := fun x hx =>
    (rightMoment_contAt hk (hr x hx)).comp_continuousWithinAt (hR x hx)
  exact hc.sub ((signed_cont _).comp_continuousOn (dot_cont hT hY))

end HawkingRadiation.Response.Endpoint
