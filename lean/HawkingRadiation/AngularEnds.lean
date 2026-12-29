import HawkingRadiation.AngularBasis

/-! # The real angular free energies exist at both ends

The horizon estimate uses no optical length bound. At infinity the
integrability of the reduced potential follows from the exterior
energy inequalities, without an ADM mass assumption. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

open Transfer

variable {e : Exterior} {Λ w r : ℝ}

private lemma cross (x y : ℝ) (hw : 0 < w) :
    |2*x*y| ≤ (1+(x^2+w^2*y^2))/w := by
  rw [le_div_iff₀ hw,← abs_of_pos hw,← abs_mul,abs_of_pos hw,abs_le]
  constructor <;> nlinarith [sq_nonneg (x+w*y),sq_nonneg (x-w*y)]

namespace Mode
variable (X : Mode e Λ w)

theorem left_deriv (hr : 1 < r) :
    HasDerivAt X.left (e.A r*Λ/r^2*(2*X.v r*X.u r)-4*X.v r^2/r) r := by
  have hp := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  refine (((X.dv hr).fun_pow 2).add (((X.du r hr).fun_pow 2).const_mul (w^2))).congr_deriv ?_
  simp only [v,centrifugal,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem right_deriv (hr : 1 < r) :
    HasDerivAt X.right
      ((deriv e.g r/r+e.A r*Λ/r^2)*(2*X.p r*X.y r)) r := by
  have hg := (e.speed_bounds hr).1
  refine (((X.dp hr).fun_pow 2).add (((X.dy hr).fun_pow 2).const_mul (w^2))).congr_deriv ?_
  simp only [potential,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private lemma coeff (hr : 1 < r) :
    |e.A r*Λ/r^2| ≤ |Λ|/r^2 := by
  rw [abs_div,abs_mul,abs_of_pos (e.A_pos hr.le),abs_of_nonneg (sq_nonneg r)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (e.lapse_le_one hr.le)) (sq_nonneg _)

theorem horizon_limit (hw : 0 < w) :
    ∃ B, Tendsto X.left (𝓝[>] 1) (𝓝 B) := by
  let F (r : ℝ) := log (1+X.left r)
  let C := |Λ|/w+4
  have hp (s : ℝ) : 0 < 1+X.left s := by unfold left; positivity
  have hd (s : ℝ) (hs : 1 < s) : ∃ d, HasDerivAt F d s ∧ |d| ≤ C := by
    refine ⟨_,((X.left_deriv hs).const_add 1).log (hp s).ne',?_⟩
    have hh := hp s
    have hs' := zero_lt_one.trans hs
    have hu : |e.A s*Λ/s^2| ≤ |Λ| :=
      (coeff hs).trans (div_le_self (abs_nonneg _) (one_le_pow₀ hs.le))
    have hj := mul_le_mul hu (cross (X.v s) (X.u s) hw) (abs_nonneg _) (abs_nonneg _)
    have hv : |4*X.v s^2/s| ≤ 4*(1+X.left s) := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hs.le).trans (by
        unfold left
        linarith [mul_nonneg (sq_nonneg w) (sq_nonneg (X.u s))])
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hj hv).trans_eq (by unfold C left; ring)
  have hm : AntitoneOn (fun s => F s-C*s) (Ioi 1) := by
    apply Transfer.anti_of_deriv (convex_Ioi _)
    intro s hs
    obtain ⟨d,h₁,h₂⟩ := hd s hs
    exact ⟨_,h₁.fun_sub ((hasDerivAt_id' s).const_mul C),by linarith [(abs_le.mp h₂).2]⟩
  have hn : MonotoneOn (fun s => F s+C*s) (Ioi 1) := by
    apply Transfer.mono_of_deriv (convex_Ioi _)
    intro s hs
    obtain ⟨d,h₁,h₂⟩ := hd s hs
    exact ⟨_,h₁.fun_add ((hasDerivAt_id' s).const_mul C),by linarith [(abs_le.mp h₂).1]⟩
  have hsub {a b : ℝ} (hb : 0 ≤ b) : a-b ≤ a+b := by linarith
  have hb : BddAbove ((fun s => F s-C*s) '' Ioi 1) := by
    refine ⟨F 2+C*2,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    have hc : 0 < C := by unfold C; positivity
    rcases le_total s 2 with he|he
    · exact le_trans (hsub (mul_nonneg hc.le (zero_lt_one.trans hs).le))
        (hn hs (show (2:ℝ) ∈ Ioi 1 by norm_num) he)
    · exact (hm (show (2:ℝ) ∈ Ioi 1 by norm_num) hs he).trans
        (hsub (by positivity))
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he := ((hm.tendsto_nhdsGT hb).add (hs.const_mul C)).rexp.sub_const 1
  refine ⟨_,he.congr fun s => ?_⟩
  simp only [sub_add_cancel,F,exp_log (hp s)]
  ring

theorem infinity_limit (hw : 0 < w) :
    ∃ B, Tendsto X.right atTop (𝓝 B) := by
  let F (r : ℝ) := log (1+X.right r)
  have hp (s : ℝ) : 0 < 1+X.right s := by unfold right; positivity
  have hd {s : ℝ} (hs : 1 < s) := ((X.right_deriv hs).const_add 1).log (hp s).ne'
  have hg : Speed e.g 1 := by
    rw [show e.g = thermal e 1 by funext s; simp [thermal]]
    exact thermal_speed e zero_lt_one
  have ht := hg.density_integrable (show (1:ℝ) < 2 by norm_num)
  have hv := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 2)).const_mul |Λ|
  have hi : IntegrableOn (deriv F) (Ioi 2) := by
    refine ((ht.add hv).div_const w).mono' (measurable_deriv F).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 1 < s := lt_trans (by norm_num : (1:ℝ) < 2) hs
    have hs₀ := zero_lt_one.trans hs'
    have hh := hp s
    unfold F
    simp only [Real.norm_eq_abs,(hd hs').deriv,abs_div,abs_of_pos hh,abs_mul,
      Pi.add_apply,Real.rpow_neg hs₀.le,Real.rpow_two,← div_eq_mul_inv]
    rw [div_le_iff₀ hh]
    have hc : |deriv e.g s/s+e.A s*Λ/s^2| ≤ density e.g s+|Λ|/s^2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (coeff hs'))
      rw [abs_div,abs_of_pos hs₀,density]
    have hz := mul_le_mul hc (cross (X.p s) (X.y s) hw) (abs_nonneg _)
      ((abs_nonneg _).trans hc)
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hz ⊢
    refine hz.trans_eq ?_
    unfold right
    ring
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (f := F)
    (fun s hs => (hd (lt_trans (by norm_num : (1:ℝ) < 2) hs)).differentiableAt.hasDerivAt) hi
  refine ⟨_,(hl.rexp.sub_const 1).congr fun s => ?_⟩
  simp only [F,exp_log (hp s)]
  ring

end Mode
end HawkingRadiation.Angular
