import HawkingRadiation.SignStep

/-! # Phase-invariant pairings and their one-dimensional estimates -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

/-- The real component of a pairing along the negative incident direction.
This normalization has operator norm one, independently of frequency. -/
def signed (w z : ℂ) : ℝ := ‖w‖^3/2 * projected w z

theorem signed_add (w z t : ℂ) : signed w (z+t) = signed w z + signed w t := by
  rw [signed,projected_add,mul_add]; rfl

theorem signed_sub (w z t : ℂ) : signed w (z-t) = signed w z - signed w t := by
  rw [signed,projected_sub,mul_sub]; rfl

theorem signed_rmul (w z : ℂ) (a : ℝ) : signed w (a * z) = a * signed w z := by
  rw [signed,projected_rmul,signed,mul_left_comm]

theorem signed_imag (w : ℂ) (a : ℝ) : signed w (Complex.I * a * w) = 0 := by
  rw [signed,projected_imag,mul_zero]

theorem signed_phase {a : ℂ} (ha : ‖a‖ = 1) (w z : ℂ) :
    signed (a*w) (a*z) = signed w z := by
  rw [signed,norm_mul,ha,one_mul,projected_phase ha,signed]

theorem signed_deriv {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (w : ℂ) (h : HasDerivAt f d x) :
    HasDerivAt (fun r => signed w (f r)) (signed w d) x :=
  (projected_deriv w h).const_mul _

theorem signed_cont (w : ℂ) : Continuous (signed w) := by
  unfold signed projected
  fun_prop

theorem signed_bound (w z : ℂ) : |signed w z| ≤ ‖z‖ := by
  rcases eq_or_ne w 0 with h|h
  · simp [signed,h]
  rw [signed,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖w‖^3/2)]
  refine (mul_le_mul_of_nonneg_left (projected_bound w z) (by positivity : 0 ≤ ‖w‖^3/2)).trans_eq ?_
  have h' := norm_pos_iff.mpr h
  field_simp

theorem signed_change (w z t : ℂ) : |signed w z - signed w t| ≤ ‖z-t‖ := by
  rw [← signed_sub]
  exact signed_bound ..

theorem dot_lmul (u v : Vec) (z : ℂ) : dot (z • u) v = z * dot u v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem dot_rmul (u v : Vec) (z : ℂ) : dot u (z • v) = z * dot u v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem dot_lsub (u v t : Vec) : dot (u-v) t = dot u t - dot v t := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem dot_rsub (u v t : Vec) : dot u (v-t) = dot u v - dot u t := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem dot_cont {u v : ℝ → Vec} {s : Set ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x => dot (u x) (v x)) s :=
  (hu.fst.mul hv.fst).add (hu.snd.mul hv.snd)

theorem dot_deriv {u v : ℝ → Vec} {a b : Vec} {x : ℝ} (hu : HasDerivAt u a x)
    (hv : HasDerivAt v b x) :
    HasDerivAt (fun y => dot (u y) (v y)) (dot a (v x) + dot (u x) b) x := by
  refine (((fst_deriv hu).fun_mul (fst_deriv hv)).fun_add
    ((snd_deriv hu).fun_mul (snd_deriv hv))).congr_deriv ?_
  unfold dot
  ring

/-- On each closed subinterval the mean-value theorem bounds the change.
No endpoint differentiability or derivative continuity is assumed. -/
theorem variation_bound {s : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn s (Icc a b))
    (hd : ∀ y ∈ Ioo a b, ∃ d : ℝ, HasDerivAt s d y ∧ |d| ≤ L) :
    |s b-s a| ≤ L*(b-a) := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope s (deriv s) hab hc
    (fun x hx => by obtain ⟨_,h,_⟩ := hd x hx; exact h.differentiableAt.hasDerivAt)
  obtain ⟨d,h,h'⟩ := hd y hy
  rw [h.deriv] at he
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he,abs_mul,abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hab.le)

/-- When only the limit of a pairing is controlled at the free end,
the derivative bound transfers to the whole normalized interval. -/
theorem variation_from_zero {s : ℝ → ℝ} {L : ℝ}
    (h₀ : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0)) (hc : ContinuousOn s (Ioc 0 1))
    (hd : ∀ y ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt s d y ∧ |d| ≤ L) :
    |s 1| ≤ L := by
  have ht := ((tendsto_const_nhds (x := s 1)).sub h₀).abs
  have hs : Tendsto (fun u : ℝ => L*(1-u)) (𝓝[>] (0:ℝ)) (𝓝 (L*(1-0))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (((tendsto_id (x := 𝓝 (0:ℝ))).const_sub 1).const_mul L))
  rw [sub_zero] at ht
  rw [sub_zero,mul_one] at hs
  apply le_of_tendsto_of_tendsto ht hs
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  exact variation_bound hu.2.le (hc.mono fun _ hx => ⟨hu.1.trans_le hx.1,hx.2⟩)
    (fun y hy => hd y ⟨hu.1.trans hy.1,hy.2⟩)

end HawkingRadiation.Response.Endpoint
