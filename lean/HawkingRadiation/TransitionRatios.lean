import HawkingRadiation.HotPhysicalLimit

/-! # Reflection coefficients of the two physical half-waves -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

def innerRatio (Q : Solution g k (Ioi t)) (r : ℝ) := rightWave Q r / leftWave Q r

def outerRatio (P : Solution g k (Ioi t)) (r : ℝ) := leftWave P r / rightWave P r

theorem outer_flux (ho : Outgoing P) (ht : 0 < t) (hr : t < r) :
    ‖rightWave P r‖^2 - ‖leftWave P r‖^2 = 1 := by
  open Complex in
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,rightWave,leftWave,
      normSq_mul,normSq_mul,normSq_div,normSq_ofReal,show normSq 2 = 4 by norm_num [normSq_apply]]
    have he := ho.area ht.le hr
    simp only [normSq_apply,wedge,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im] at he ⊢
    linarith

theorem inner_flux (hi : Incoming Q) (ht : 0 < t) (hr : t < r) :
    ‖leftWave Q r‖^2 - ‖rightWave Q r‖^2 = t^2 := by
  open Complex in
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,rightWave,leftWave,
      normSq_mul,normSq_mul,normSq_div,normSq_ofReal,show normSq 2 = 4 by norm_num [normSq_apply]]
    have he := hi.area ht hr
    rw [div_pow, ← neg_div, eq_div_iff (pow_ne_zero 2 (ht.trans hr).ne')] at he
    simp only [normSq_apply,wedge,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im] at he ⊢
    linarith

theorem inner_size (hi : Incoming Q) (ht : 0 < t) (hr : t < r) :
    t ≤ ‖leftWave Q r‖ ∧ ‖leftWave Q r‖ ≤ r ∧ ‖rightWave Q r‖ ≤ r := by
  have he := inner_flux hi ht hr
  have hu : ‖leftWave Q r‖ ≤ r := by
    obtain ⟨hu,hv⟩ := (hi.contracts ht hr).rows
    rw [Complex.normSq_eq_norm_sq] at hu hv
    have hu' : ‖Q.field r‖ ≤ 1 := by nlinarith
    have hv' : ‖Q.velocity r‖ ≤ 1 := by nlinarith
    have hd := norm_add_le (Q.field r) (Complex.I*Q.velocity r)
    rw [norm_mul,Complex.norm_I,one_mul] at hd
    rw [leftWave,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg (ht.trans hr).le,
      show ‖(2:ℂ)‖ = 2 by norm_num]
    nlinarith [ht.trans hr]
  exact ⟨by nlinarith [norm_nonneg (leftWave Q r),sq_nonneg ‖rightWave Q r‖],hu,by
    nlinarith [norm_nonneg (leftWave Q r),ht.trans hr]⟩

theorem outer_size (ho : Outgoing P) (ht : 0 < t) (hr : t < r) :
    1 ≤ ‖rightWave P r‖ := by
  nlinarith [outer_flux ho ht hr, norm_nonneg (rightWave P r), sq_nonneg ‖leftWave P r‖]

theorem inner_lt (hi : Incoming Q) (ht : 0 < t) (hr : t < r) :
    ‖innerRatio Q r‖ < 1 := by
  rw [innerRatio,norm_div,div_lt_one (ht.trans_le (inner_size hi ht hr).1)]
  nlinarith [inner_flux hi ht hr,norm_nonneg (rightWave Q r),norm_nonneg (leftWave Q r)]

theorem outer_lt (ho : Outgoing P) (ht : 0 < t) (hr : t < r) :
    ‖outerRatio P r‖ < 1 := by
  rw [outerRatio,norm_div,div_lt_one (zero_lt_one.trans_le (outer_size ho ht hr))]
  nlinarith [outer_flux ho ht hr,norm_nonneg (rightWave P r),norm_nonneg (leftWave P r)]

theorem inner_zero (hi : Incoming Q) (ht : 0 < t) : Tendsto (innerRatio Q) (𝓝[>] t) (𝓝 0) := by
  obtain ⟨hu,hv⟩ := incoming_parts hi ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [innerRatio,norm_div,zero_div] using! hv.div hu ht.ne'

theorem outer_zero (ho : Outgoing P) (hg : Speed g t) (hk : 0 < k) :
    Tendsto (outerRatio P) atTop (𝓝 0) := by
  obtain ⟨hu,hv⟩ := outgoing_parts ho hg hk
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [outerRatio,norm_div,zero_div] using! hu.div hv one_ne_zero

end HawkingRadiation.Response
