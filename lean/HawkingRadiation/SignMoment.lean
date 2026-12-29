import HawkingRadiation.SignPair
import HawkingRadiation.SignSlowField

/-! # Cumulative moments for the two inhomogeneous wave equations -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

variable {k r b : ℝ}

abbrev actualC (k : ℝ) : ℝ → Vec := row (outer k)
abbrev actualY (k : ℝ) : ℝ → Vec := col (inner k)

theorem dot_actual (k : ℝ) (hr : 1 < r) : dot (actualC k r) (actualY k r) = W k :=
  (W_eq k hr).symm

theorem actualC_deriv (k : ℝ) (hr : 1 < r) :
    HasDerivAt (actualC k) (rate k r • J (actualC k r) + (2/r) • D (actualC k r)) r := by
  have hd := row_deriv (outer k) scale_pos hr
  rw [schwarzschild_speed] at hd
  exact hd

theorem actualY_deriv (k : ℝ) (hr : 1 < r) :
    HasDerivAt (actualY k) (rate k r • J (actualY k r) - (2/r) • D (actualY k r)) r := by
  have hd := col_deriv (inner k) scale_pos hr
  rw [schwarzschild_speed] at hd
  exact hd

theorem actualY_bound (hk : 0 < k) (hr : 1 < r) : N (actualY k r) ≤ 2 :=
  N_col ((baseModes 1).inc hk) scale_pos hr

theorem actualC_bound (hk : 0 < k) (hw : scale*k ≤ 4) (hr : 1 < r) (hb : r ≤ radius) :
    N (actualC k r) ≤ 600 := by
  refine (N_row (baseModes 1).speed ((baseModes 1).out hk) scale_pos hk hr).trans ?_
  change 100*(1+scale*k*r) ≤ 600
  unfold radius at hb
  nlinarith only [mul_le_mul_of_nonneg_right hw (zero_lt_one.trans hr).le,hb]

theorem W_upper (hk : 0 < k) (hw : scale*k ≤ 4) : ‖W k‖ ≤ 1200 := by
  rw [← dot_actual k radius_gt]
  exact (dot_le ..).trans ((mul_le_mul (actualC_bound hk hw radius_gt le_rfl)
    (actualY_bound hk radius_gt) (N_nonneg _) (by norm_num)).trans (by norm_num))

def factor (k : ℝ) := 2 * weight k / ‖W k‖^3

def leftMoment (k r : ℝ) := (∫ x in (1:ℝ)..r, integrand k x) / factor k

def rightMoment (k r : ℝ) := spectral k / factor k - leftMoment k r

def drive (k r : ℝ) := (coupling k r : ℂ) * dot (actualC k r) (J (actualY k r))

theorem factor_pos (hk : 0 < k) : 0 < factor k :=
  div_pos (mul_pos (by norm_num) (weight_pos hk)) (pow_pos (norm_pos_iff.mpr (W_ne hk)) _)

theorem factor_signed (hk : 0 < k) (z : ℂ) : factor k * signed (W k) z =
    weight k * projected (W k) z := by
  have hn := norm_pos_iff.mpr (W_ne hk)
  unfold factor signed
  field_simp

theorem drive_eq (hk : 0 < k) (hr : 1 < r) :
    integrand k r / factor k = signed (W k) (drive k r) := by
  rw [div_eq_iff (factor_pos hk).ne',mul_comm _ (factor k),factor_signed hk,integrand_projected hk hr]
  simp only [drive,turn,dot,actualC,actualY,row,col,J,mul_neg,sub_eq_add_neg]

private theorem tangent_cont (hr : 1 < r) (hb : r ≠ radius) : ContinuousAt tangent r := by
  rcases hb.lt_or_gt with h|h
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [Iio_mem_nhds h,Ioi_mem_nhds hr] with x hx hx'
    rw [tangent,schwarzschild_tangent hx' radius_gt,ite_eq_left (show x < radius from hx)]
  have hc : ContinuousAt (fun x : ℝ =>
      (radius-1)*((1+4*(radius-1))/(x-1)^2 - 2/(x-1))) r := by
    have hn := (sub_pos.mpr hr).ne'
    fun_prop (disch := positivity)
  apply hc.congr
  filter_upwards [Ioi_mem_nhds h] with x hx
  change radius < x at hx
  rw [tangent,schwarzschild_tangent (radius_gt.trans hx) radius_gt,ite_eq_right (not_lt.mpr hx.le)]

private theorem integrand_cont (hk : 0 < k) (hr : 1 < r) (hb : r ≠ radius) :
    ContinuousAt (integrand k) r := by
  have hj := (baseModes 1).atCut_joint (baseModes 1) hk (onExterior hr)
  have hu : ContinuousAt (fun x : ℝ => (k,scale*x)) r := by fun_prop
  exact ((tangent_cont hr hb).mul (continuousAt_const.mul
    (hj.comp (x := r) (f := fun x : ℝ => (k,scale*x)) hu))).mul continuousAt_const

theorem leftMoment_cont (hk : 0 < k) (b : ℝ) : ContinuousOn (leftMoment k) (Icc 1 b) := by
  rcases le_or_gt 1 b with h|h
  · have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 1) (b := b) (f := integrand k)
      (by rw [uIcc_of_le h]
          exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
            ((integrand_integrable hk).mono_set Ioc_subset_Ioi_self))
    rw [uIcc_of_le h] at hc
    exact hc.div_const _
  exact fun _ hx => (h.not_ge (hx.1.trans hx.2)).elim

theorem leftMoment_contAt (hk : 0 < k) (hr : 1 < r) : ContinuousAt (leftMoment k) r :=
  (leftMoment_cont hk (r+1)).continuousAt (Icc_mem_nhds hr (by linarith))

theorem rightMoment_contAt (hk : 0 < k) (hr : 1 < r) : ContinuousAt (rightMoment k) r :=
  continuousAt_const.sub (leftMoment_contAt hk hr)

theorem leftMoment_zero (k : ℝ) : leftMoment k 1 = 0 := by simp [leftMoment]

theorem rightMoment_limit (hk : 0 < k) : Tendsto (rightMoment k) atTop (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Ioi 1 (integrand_integrable hk)
    (tendsto_id (x := atTop))
  have h : Tendsto (leftMoment k) atTop (𝓝 (spectral k / factor k)) := ht.div_const _
  unfold rightMoment
  simpa only [sub_self] using h.const_sub (spectral k / factor k)

theorem leftMoment_deriv (hk : 0 < k) (hr : 1 < r) (hb : r ≠ radius) :
    HasDerivAt (leftMoment k) (signed (W k) (drive k r)) r := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
    ((integrand_integrable hk).mono_set Ioc_subset_Ioi_self)
  have ho : IsOpen (Ioi (1:ℝ) ∩ {radius}ᶜ) := isOpen_Ioi.inter isClosed_singleton.isOpen_compl
  rw [← drive_eq hk hr]
  exact (intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter ho
      (fun _ hx => integrand_cont hk hx.1 hx.2) r ⟨hr,hb⟩)
    (integrand_cont hk hr hb)).div_const _

theorem rightMoment_deriv (hk : 0 < k) (hr : radius < r) :
    HasDerivAt (rightMoment k) (-signed (W k) (drive k r)) r :=
  (leftMoment_deriv hk (radius_gt.trans hr) hr.ne').const_sub _

/-- A common phase is used for the row and its variation. The second
error concerns the one real component affecting the luminosity. -/
def OuterApprox (k r : ℝ) (C T : Vec) (ε δ : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ N (z • actualC k r-C) ≤ ε ∧
    |rightMoment k r-signed (z*W k) (dot T (actualY k r))| ≤ δ

/-- Incoming data at the matching radius. Its phase may be chosen
independently of the phase in the outgoing approximation. -/
def InnerApprox (k : ℝ) (Y U : Vec) (ε δ : ℝ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ N (z • actualY k radius-Y) ≤ ε ∧
    |leftMoment k radius-signed (z*W k) (dot (actualC k radius) U)| ≤ δ

end HawkingRadiation.Response.Endpoint
