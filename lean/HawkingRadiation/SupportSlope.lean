import HawkingRadiation.SupportIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The unique minimizing support

The integrated support inequality gives a comparison of the exponents
at any two slopes. Thus strict monotonicity of the scalar root equation
does not require differentiating the selected roots under the integral.
-/

noncomputable section

open Set Real

namespace HawkingRadiation.Support

variable {l m C : ℝ}

/-- The positive exponent whose negative appears in the root equation. -/
def costExponent (l : ℝ) : ℝ := K l (1/4) + (1+l)*G l (1/4)

theorem costExponent_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    47/1000 < costExponent l ∧ costExponent l < 83/1000 := by
  have hk := K_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)
  have hg := G_bounds hl (show (0:ℝ) ≤ 1/4 by norm_num)
  have hg0 : 0 ≤ G l (1/4) := by linarith [hg.1]
  unfold costExponent
  constructor
  · linarith only [hk.1, hg.1, mul_le_mul_of_nonneg_right hl.1 hg0]
  · linarith only [hk.2, hg.2, mul_le_mul_of_nonneg_right hl.2 hg0]

theorem costExponent_antitone : AntitoneOn costExponent (Icc (59/100 : ℝ) (63/100)) := by
  intro l hl m hm h
  have h₀ : (0:ℝ) ≤ 1/4 := by norm_num
  have hg : G m (1/4) ≤ G l (1/4) := G_antitone h₀ hl hm h
  unfold costExponent
  linarith only [K_tangent hm hl h₀,
    mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+l by linarith [hl.1])]

def slopeLHS (C l : ℝ) : ℝ := 2*l*C * exp (-costExponent l)

theorem slopeLHS_eq (C l : ℝ) :
    slopeLHS C l = 2*l*C * exp (-K l (1/4) - (1+l)*G l (1/4)) := by
  simp only [slopeLHS, costExponent, neg_add, sub_eq_add_neg]

theorem slopeLHS_strictMono (hC : 0 < C) :
    StrictMonoOn (slopeLHS C) (Icc (59/100 : ℝ) (63/100)) := by
  intro l hl m hm h
  have hlo : 0 < l := by linarith [hl.1]
  have h₁ : 2*l*C < 2*m*C := mul_lt_mul_of_pos_right (by linarith) hC
  have h₂ : exp (-costExponent l) ≤ exp (-costExponent m) :=
    exp_le_exp.mpr (neg_le_neg (costExponent_antitone hl hm h.le))
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h₁ h₂ (by positivity) (exp_pos _)

theorem continuousOn_slopeLHS (C : ℝ) :
    ContinuousOn (slopeLHS C) (Icc (59/100 : ℝ) (63/100)) := by
  have hk := continuousOn_K (1/4)
  have hg := continuousOn_G (1/4)
  unfold slopeLHS costExponent
  fun_prop

theorem slopeLHS_left (hC : C ≤ 241/20) : slopeLHS C (59/100) < 12*π - 2*C := by
  have hb := (costExponent_bounds (l := 59/100) (by constructor <;> norm_num)).1
  have hp := Real.pi_gt_d4
  have hh : 0 < 12*π - 2*C := by linarith
  unfold slopeLHS
  rw [exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (exp_pos _)).mpr
  have he : 1047/1000 ≤ exp (costExponent (59/100)) := by
    linarith only [hb, add_one_le_exp (costExponent (59/100))]
  linarith only [hp, hC, mul_le_mul_of_nonneg_left he hh.le]

theorem slopeLHS_right (hC : 12 ≤ C) : 12*π - 2*C < slopeLHS C (63/100) := by
  have hb := (costExponent_bounds (l := 63/100) (by constructor <;> norm_num)).2
  have he : 917/1000 ≤ exp (-costExponent (63/100)) := by
    linarith only [hb, add_one_le_exp (-costExponent (63/100))]
  unfold slopeLHS
  linarith only [Real.pi_lt_d2, hC,
    mul_le_mul_of_nonneg_left he (show 0 ≤ C by linarith)]

/-- A slightly wider enclosure than the numerical one in the paper suffices. -/
theorem slope_existsUnique_of_bounds (h₁ : 12 ≤ C) (h₂ : C ≤ 241/20) :
    ∃! l : ℝ, l ∈ Icc (59/100 : ℝ) (63/100) ∧ slopeLHS C l = 12*π - 2*C := by
  obtain ⟨l, hl, hr⟩ := intermediate_value_Icc (by norm_num) (continuousOn_slopeLHS C)
    (show 12*π - 2*C ∈ Icc (slopeLHS C (59/100)) (slopeLHS C (63/100)) from
      ⟨(slopeLHS_left h₂).le, (slopeLHS_right h₁).le⟩)
  have hC : 0 < C := by linarith
  exact ⟨l, ⟨hl, hr⟩, fun m hm =>
    (slopeLHS_strictMono hC).injOn hm.1 hl (hm.2.trans hr.symm)⟩

/-- The slope equation in the notation of the mass--lapse calculation. -/
theorem slope_existsUnique (h₁ : 120392/10000 < C) (h₂ : C < 120394/10000) :
    ∃! l : ℝ, l ∈ Icc (59/100 : ℝ) (63/100) ∧
      2*l*C * exp (-K l (1/4) - (1+l)*G l (1/4)) = 12*π - 2*C := by
  simpa only [slopeLHS_eq] using
    (slope_existsUnique_of_bounds (C := C) (by linarith) (by linarith))

open Classical in
/-- The selected support for the prescribed thermal moment. -/
def lambdaStar (C : ℝ) : ℝ :=
  if h : 12 ≤ C ∧ C ≤ 241/20 then (slope_existsUnique_of_bounds h.1 h.2).exists.choose else 0

theorem lambdaStar_spec (h₁ : 12 ≤ C) (h₂ : C ≤ 241/20) :
    lambdaStar C ∈ Icc (59/100 : ℝ) (63/100) ∧
      slopeLHS C (lambdaStar C) = 12*π - 2*C := by
  unfold lambdaStar
  rw [dite_eq_left (And.intro h₁ h₂)]
  exact (slope_existsUnique_of_bounds h₁ h₂).exists.choose_spec

theorem lambdaStar_mem (h₁ : 12 ≤ C) (h₂ : C ≤ 241/20) :
    lambdaStar C ∈ Ioo (59/100 : ℝ) (63/100) := by
  obtain ⟨hl, hr⟩ := lambdaStar_spec h₁ h₂
  constructor
  · apply hl.1.lt_of_ne
    intro e
    rw [← e] at hr
    exact (slopeLHS_left h₂).ne hr
  · apply hl.2.lt_of_ne
    intro e
    rw [e] at hr
    exact (slopeLHS_right h₁).ne' hr

theorem lambdaStar_eq (h₁ : 12 ≤ C) (h₂ : C ≤ 241/20) :
    2*lambdaStar C*C * exp (-K (lambdaStar C) (1/4) -
      (1+lambdaStar C)*G (lambdaStar C) (1/4)) = 12*π - 2*C := by
  rw [← slopeLHS_eq]
  exact (lambdaStar_spec h₁ h₂).2

end HawkingRadiation.Support
