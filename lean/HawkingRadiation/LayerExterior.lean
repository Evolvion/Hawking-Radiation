import HawkingRadiation.LayerInverse

/-! # The assembled smooth exterior -/

noncomputable section

open Set Real Filter
open scoped Topology ContDiff

namespace HawkingRadiation.Layer
open Support

variable {ι : Type} [Paths ι] {l : ι} {δ r : ℝ}

def Ar (l : ι) (δ : ℝ) : ℝ → ℝ := A l δ ∘ back l δ
def Br (l : ι) (δ : ℝ) : ℝ → ℝ := B l δ ∘ back l δ
def qr (l : ι) (δ : ℝ) : ℝ → ℝ := q δ ∘ back l δ
def Fr (l : ι) (δ : ℝ) := metricF id (Br l δ) (qr l δ)
def Qr (l : ι) (δ : ℝ) := pressureQ id (Br l δ) (qr l δ)

def Ur (l : ι) (δ r : ℝ) := r * W l δ (back l δ r) / velocity l δ (back l δ r)
def Er (l : ι) (δ r : ℝ) := density (Fr l δ r) (Qr l δ r) (Ur l δ r)

theorem Br_pos (l : ι) (r : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : 0 < Br l δ r :=
  B_pos l _ (by linarith [hδ.2])

theorem Ur_nonneg (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 0 ≤ r) : 0 ≤ Ur l δ r :=
  div_nonneg (mul_nonneg hr (W_nonneg hl _ _)) (velocity_pos hl hδ _).le

theorem Qr_nonneg (l : ι) (δ r : ℝ) : 0 ≤ Qr l δ r :=
  div_nonneg (mul_nonneg (q_mem _ _).1 (sq_nonneg _)) (sq_nonneg _)

theorem ratio_back (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (r : ℝ) :
    r / Br l δ r = shape l δ (back l δ r) := by
  apply (div_eq_iff (Br_pos l r hδ).ne').mpr
  exact (rad_back hl hδ r).symm

theorem core_before (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 0 < r) (hr' : r < rad l δ 0) :
    Fr l δ r = RN δ r ∧ Ar l δ r = A l δ 0 ∧ Qr l δ r = (1-δ)/r^2 ∧ Ur l δ r = 0 := by
  have hu : back l δ r < 0 := by
    apply (rad_strictMono hl hδ).lt_iff_lt.mp
    rw [rad_back hl hδ]
    exact hr'
  have he : Br l δ r = 2-δ := (B_ends hl δ).1 _ hu.le
  have hq : qr l δ r = ci δ := by
    rw [qr, Function.comp_apply, q_left δ hu.le, charge_eq ⟨hδ.1.le, hδ.2⟩]
  have hd : 0 < 2-δ := by linarith [hδ.2]
  have hw : Qr l δ r = (1-δ)/r^2 := by
    rw [Qr, pressureQ, id_eq, he, hq, ci, div_mul_cancel₀ _ (by positivity)]
  refine ⟨?_, (A_ends hl δ).1 _ hu.le, hw, ?_⟩
  · change 1 - Br l δ r / r + Qr l δ r = RN δ r
    rw [hw, he, RN]
    field_simp
    ring
  · rw [Ur, W_zero l δ (show back l δ r ∉ Icc (0:ℝ) 1 from fun h => hu.not_ge h.1),
      mul_zero, zero_div]

theorem core_region (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 0 < r) (hr' : r ≤ 3) :
    Fr l δ r = RN δ r ∧ Ar l δ r = A l δ 0 ∧ Qr l δ r = (1-δ)/r^2 ∧ Ur l δ r = 0 :=
  core_before hl hδ hr (hr'.trans_lt (left_boundary hl hδ))

theorem vacuum_after (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : rad l δ 1 < r) :
    Fr l δ r = 1 - B l δ 1/r ∧ Ar l δ r = 1 ∧ Qr l δ r = 0 ∧ Ur l δ r = 0 := by
  have hu : 1 < back l δ r := by
    apply (rad_strictMono hl hδ).lt_iff_lt.mp
    rw [rad_back hl hδ]
    exact hr
  have hb : Br l δ r = B l δ 1 := (B_ends hl δ).2 _ hu.le
  have hq : qr l δ r = 0 := q_right δ hu.le
  have hw : Qr l δ r = 0 := by rw [Qr, pressureQ, hq, zero_mul, zero_div]
  refine ⟨?_, (A_ends hl δ).2 _ hu.le, hw, ?_⟩
  · change 1 - Br l δ r / r + Qr l δ r = _
    rw [hw, hb, add_zero]
  · rw [Ur, W_zero l δ (show back l δ r ∉ Icc (0:ℝ) 1 from fun h => hu.not_ge h.2),
      mul_zero, zero_div]

theorem vacuum_region (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 6 ≤ r) :
    Fr l δ r = 1 - B l δ 1/r ∧ Ar l δ r = 1 ∧ Qr l δ r = 0 ∧ Ur l δ r = 0 :=
  vacuum_after hl hδ ((right_boundary hl hδ).trans_le hr)

theorem Fr_pos (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 1 < r) : 0 < Fr l δ r := by
  have hr0 : 0 < r := by linarith
  by_cases hu : back l δ r ≤ 0
  · have hb : Br l δ r = 2-δ := (B_ends hl δ).1 _ hu
    have hq : qr l δ r = ci δ := by
      rw [qr, Function.comp_apply, q_left δ hu, charge_eq ⟨hδ.1.le, hδ.2⟩]
    have hd : 0 < 2-δ := by linarith [hδ.2]
    have he : Fr l δ r = RN δ r := by
      rw [Fr, metricF, pressureQ, id_eq, hq, hb, ci, div_mul_cancel₀ _ (by positivity), RN]
      field_simp
      ring
    rw [he, RN]
    exact mul_pos (sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by linarith)))
      (sub_pos.mpr ((div_lt_iff₀ hr0).mpr (by linarith [hδ.1])))
  · have hx := aux_gt hl δ (back l δ r)
    rw [aux_eq_shape l δ (le_of_not_ge hu), ← ratio_back hl hδ, lt_div_iff₀ (Br_pos l r hδ)] at hx
    have hb : Br l δ r / r < 1 := (div_lt_iff₀ hr0).mpr (by linarith [Br_pos l r hδ])
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hb) (Qr_nonneg l δ r)

private theorem log_flows (hl : l ∈ Paths.domain) (δ u : ℝ) :
    T l δ u = -N (shape l δ u) (q δ u) * W l δ u ∧
    dq δ u = -D (shape l δ u) (q δ u) * W l δ u := by
  by_cases hu : 0 ≤ u
  · rw [← aux_eq_shape l δ hu, T, W]
    have h := D_pos_aux (aux_gt hl δ u).le (q_mem δ u)
    exact ⟨rfl, by field_simp⟩
  · have h : u ∉ Icc (0:ℝ) 1 := fun hv => hu hv.1
    rw [T_zero l δ h, dq_zero δ h, W_zero l δ h, mul_zero, mul_zero]
    exact ⟨rfl,rfl⟩

theorem radial_equations (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 1 < r) :
    Equations id (Ar l δ) (Fr l δ) (Qr l δ) r 1 (Ur l δ r) := by
  have hr0 : 0 < r := by linarith
  have hv := velocity_pos hl hδ (back l δ r)
  have hc : 0 ≤ qr l δ r := (q_mem δ _).1
  apply equations_of_flow (r := id) (B := Br l δ) (q := qr l δ) hr0 (Br_pos l r hδ)
    hc (Ur_nonneg hl hδ hr0.le) (Fr_pos hl hδ hr) (hasDerivAt_id r)
  · convert (dA hl δ (back l δ r)).comp r (dback hl hδ r) using 1
    · rfl
    simp only [Ar, Function.comp_apply, id_eq, Ur]
    field_simp
  · rw [id_eq, ratio_back hl hδ]
    convert (dB hl δ (back l δ r)).comp r (dback hl hδ r) using 1
    · rfl
    rw [(log_flows hl _ _).1]
    simp only [Br, qr, Function.comp_apply, Ur]
    field_simp
  · rw [id_eq, ratio_back hl hδ]
    convert (q_hasDeriv δ (back l δ r)).comp r (dback hl hδ r) using 1
    · rfl
    rw [(log_flows hl _ _).2]
    simp only [qr, Function.comp_apply, Ur]
    field_simp

theorem velocity_smooth (hl : l ∈ Paths.domain) (δ : ℝ) :
    ContDiff ℝ ∞ (velocity l δ) := by
  rw [show velocity l δ = deriv (rad l δ) from funext (fun u => (drad hl δ u).deriv.symm)]
  exact (contDiff_infty_iff_deriv.mp (rad_smooth hl δ)).2

theorem fields_smooth (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) :
    ContDiffOn ℝ ∞ (Fr l δ) (Ioi 0) ∧ ContDiff ℝ ∞ (Ar l δ) ∧
      ContDiffOn ℝ ∞ (Qr l δ) (Ioi 0) ∧ ContDiffOn ℝ ∞ (Er l δ) (Ioi 0) := by
  have hb : ContDiff ℝ ∞ (Br l δ) := (B_smooth hl δ).comp (back_smooth hl hδ)
  have hq : ContDiff ℝ ∞ (qr l δ) := (q_smooth δ).comp (back_smooth hl hδ)
  have hU : ContDiff ℝ ∞ (Ur l δ) := by
    have bw := (W_smooth hl δ).comp (back_smooth hl hδ)
    have bv := (velocity_smooth hl δ).comp (back_smooth hl hδ)
    exact (contDiff_id.mul bw).div bv (fun _ => (velocity_pos hl hδ _).ne')
  have hQ : ContDiffOn ℝ ∞ (Qr l δ) (Ioi 0) := by
    intro x hx
    have h₀ : 0 < x := hx
    apply ContDiffAt.contDiffWithinAt
    unfold Qr pressureQ
    fun_prop (disch := positivity)
  have hF : ContDiffOn ℝ ∞ (Fr l δ) (Ioi 0) := by
    have h : ContDiffOn ℝ ∞ (fun x => Br l δ x / x) (Ioi 0) :=
      hb.contDiffOn.div contDiffOn_id (fun _ hx => (mem_Ioi.mp hx).ne')
    exact (contDiffOn_const.sub h).add hQ
  exact ⟨hF, (A_smooth hl δ).comp (back_smooth hl hδ), hQ,
    (hF.mul hU.contDiffOn).add (hQ.div_const 2)⟩

theorem horizon_fields (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) :
    Fr l δ 1 = 0 ∧ Qr l δ 1 = 1-δ ∧ Er l δ 1 = (1-δ)/2 := by
  obtain ⟨hf, _, hq, _⟩ := core_region hl hδ (r := 1) zero_lt_one (by norm_num)
  simp only [RN, div_one, sub_self, zero_mul] at hf
  simp only [one_pow, div_one] at hq
  exact ⟨hf, hq, by simp only [Er, density, hf, hq, zero_mul, zero_add]⟩

/-- A genuine smooth exterior with the prescribed charged core and
vacuum tail. The dominant energy condition includes both interfaces. -/
def exterior (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : Exterior where
  f := Fr l δ
  A := Ar l δ
  P := fun r => -Qr l δ r/2
  E := Er l δ
  S := Er l δ
  cf := (fields_smooth hl hδ).1.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cA := (fields_smooth hl hδ).2.1.continuous.continuousOn
  cP := ((fields_smooth hl hδ).2.2.1.continuousOn.neg.div_const 2).mono
    (Ici_subset_Ioi.mpr zero_lt_one)
  horizon := (horizon_fields hl hδ).1
  regular := by
    rw [(horizon_fields hl hδ).2.1, (horizon_fields hl hδ).2.2]
    ring
  nondegenerate := by rw [(horizon_fields hl hδ).2.1]; linarith [hδ.1]
  f_pos := fun hr => Fr_pos hl hδ hr
  A_pos := fun _ => exp_pos _
  normalized := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (6:ℝ)] with r hr
    exact (vacuum_region hl hδ hr).2.1.symm
  radial := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · rw [(horizon_fields hl hδ).2.1, (horizon_fields hl hδ).2.2, abs_le]
      constructor <;> linarith [hδ.2]
    exact (radial_equations hl hδ hr).radial
  tangential := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr
    · rw [(horizon_fields hl hδ).2.2, abs_of_nonneg (by linarith [hδ.2] : 0 ≤ (1-δ)/2)]
    exact (radial_equations hl hδ hr).tangential
  df := by
    intro r hr
    simpa only [one_mul, id_eq, Er] using (radial_equations hl hδ hr).df
  dA := by
    intro r hr
    have h := radial_equations hl hδ hr
    rw [Er, h.control]
    simpa only [one_mul, id_eq] using h.dA
  dP := by
    intro r hr
    have h := radial_equations hl hδ hr
    simp only [Er, h.control]
    simpa only [one_mul, id_eq] using h.dP

theorem exterior_temperature (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : (exterior hl hδ).τ = δ * A l δ 0 := by
  change Ar l δ 1 * (1 + 2 * (-Qr l δ 1 / 2)) = _
  rw [(core_region hl hδ (r := 1) zero_lt_one (by norm_num)).2.1, (horizon_fields hl hδ).2.1]
  ring

theorem exterior_mass (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (hr : 6 ≤ r) : (exterior hl hδ).Mg r = B l δ 1 := by
  have hr0 : 0 < r := by linarith
  change r*(1-Ar l δ r * Fr l δ r) = _
  rw [(vacuum_region hl hδ hr).1, (vacuum_region hl hδ hr).2.1]
  field_simp
  ring

end HawkingRadiation.Layer
