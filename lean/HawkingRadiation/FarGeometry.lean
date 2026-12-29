import HawkingRadiation.TransferTail

/-!
# The dip identity and the far potential

All derivatives are ordinary derivatives on the open exterior. An explicit
decreasing majorant controls the variation of the regular potential,
without an ADM bound or extra differentiability of the stress tensor.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation

namespace Exterior

variable (e : Exterior) {r : ℝ}

/-- The quantity r D₁ of the dip identity, in horizon units. -/
def dip (r : ℝ) : ℝ := r * e.A r * (3 * (1 - e.f r) + 2 * e.P r)

theorem dip_identity (hr : 1 < r) :
    HasDerivAt e.dip (2 * r * deriv e.A r + 4 * e.A r * (e.E r + e.S r)) r := by
  have hr₀ := zero_lt_one.trans hr
  have hf := e.f_pos hr
  rw [(e.dA hr).deriv]
  refine (((hasDerivAt_id' r).fun_mul (e.dA hr)).fun_mul
    ((((e.df hr).const_sub 1).const_mul 3).fun_add ((e.dP hr).const_mul 2))).congr_deriv ?_
  field_simp
  ring

theorem dip_slope (hr : 1 < r) : 0 ≤ deriv e.dip r := by
  have hr₀ := zero_lt_one.trans hr
  have hu := e.U_nonneg hr
  have h₀ := e.A_pos hr.le
  have hs : 0 ≤ e.E r + e.S r := by linarith [(abs_le.mp (e.tangential hr.le)).1]
  rw [(e.dip_identity hr).deriv, (e.dA hr).deriv]
  unfold U at hu
  positivity

theorem dip_mono : MonotoneOn e.dip (Ici 1) := by
  have hc : ContinuousOn e.dip (Ici 1) := by
    have hcA := e.cA
    have hcP := e.cP
    have hcf := e.cf
    unfold dip
    fun_prop
  exact monotone_from_horizon hc fun _ hr =>
    ⟨_, (e.dip_identity hr).differentiableAt.hasDerivAt, e.dip_slope hr⟩

theorem dip_pos (hr : 1 ≤ r) : 0 < e.dip r := by
  refine lt_of_lt_of_le ?_ (e.dip_mono (mem_Ici.mpr le_rfl) hr hr)
  rw [dip, e.horizon, one_mul]
  exact mul_pos (e.A_pos le_rfl) (by linarith [e.nondegenerate])

end Exterior

namespace Transfer.Far

variable {e : Exterior} {t r B : ℝ}

def A (e : Exterior) (t r : ℝ) := e.A (r / t)
def f (e : Exterior) (t r : ℝ) := e.f (r / t)
def δ (e : Exterior) (t r : ℝ) := 1 - A e t r ^ 2 * f e t r
def q (e : Exterior) (t r : ℝ) := δ e t r / r ^ 2
def W (e : Exterior) (t r : ℝ) := A e t r * (t * e.dip (r / t)) / r ^ 3
def U (e : Exterior) (t r : ℝ) := 2 * (1 - A e t r ^ 2) / r ^ 2
def V (e : Exterior) (t r : ℝ) := f e t r * (W e t r + U e t r - 2 * q e t r)

theorem A_bounds (e : Exterior) (ht : 0 < t) (hr : t < r) : A e t r ∈ Ioc (0:ℝ) 1 :=
  ⟨e.A_pos ((one_lt_div ht).mpr hr).le, e.lapse_le_one ((one_lt_div ht).mpr hr).le⟩

theorem f_bounds (e : Exterior) (ht : 0 < t) (hr : t < r) : f e t r ∈ Ioo (0:ℝ) 1 :=
  ⟨e.f_pos ((one_lt_div ht).mpr hr), e.f_lt_one ((one_lt_div ht).mpr hr).le⟩

theorem δ_bounds (e : Exterior) (ht : 0 < t) (hr : t < r) :
    0 < δ e t r ∧ δ e t r ≤ 1 ∧ 1 - f e t r ≤ δ e t r ∧
    1 - A e t r ≤ δ e t r ∧ δ e t r ≤ 2 * (1 - thermal e t r) := by
  obtain ⟨ha, ha'⟩ := A_bounds e ht hr
  obtain ⟨hf, hf'⟩ := f_bounds e ht hr
  have hl := pow_le_one₀ ha.le ha' (n := 2)
  change 0 < 1 - A e t r ^ 2 * f e t r ∧ 1 - A e t r ^ 2 * f e t r ≤ 1 ∧
    1 - f e t r ≤ 1 - A e t r ^ 2 * f e t r ∧ 1 - A e t r ≤ 1 - A e t r ^ 2 * f e t r ∧
    1 - A e t r ^ 2 * f e t r ≤ 2 * (1 - A e t r * f e t r)
  have he := mul_le_of_le_one_left hf.le hl
  have hp := mul_le_of_le_one_right (sq_nonneg (A e t r)) hf'.le
  constructor
  · linarith
  constructor
  · exact sub_le_self _ (by positivity)
  constructor
  · linarith
  constructor
  · nlinarith
  · linarith only [hf', mul_nonneg (sq_nonneg (1 - A e t r)) hf.le]

theorem dA (e : Exterior) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (A e t) (A e t r * e.U (r / t) / r) r := by
  have h₀ := ht.trans hr
  refine ((e.dA ((one_lt_div ht).mpr hr)).comp r
    ((hasDerivAt_id' r).div_const t)).congr_deriv ?_
  unfold A Exterior.U
  field_simp

theorem df (e : Exterior) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (f e t) ((1 - f e t r - 2 * e.E (r / t)) / r) r := by
  have h₀ := ht.trans hr
  refine ((e.df ((one_lt_div ht).mpr hr)).comp r
    ((hasDerivAt_id' r).div_const t)).congr_deriv ?_
  unfold f
  field_simp

theorem A_slope (e : Exterior) (ht : 0 < t) (hr : t < r) :
    0 ≤ deriv (A e t) r := by
  have h₀ := ht.trans hr
  have hu := e.U_nonneg ((one_lt_div ht).mpr hr)
  have ha := (A_bounds e ht hr).1
  rw [(dA e ht hr).deriv]
  positivity

theorem f_slope (e : Exterior) (ht : 0 < t) (hr : t < r) :
    r * deriv (f e t) r ≤ δ e t r := by
  have h₀ := ht.trans hr
  rw [(df e ht hr).deriv, mul_div_cancel₀ _ h₀.ne']
  linarith [(δ_bounds e ht hr).2.2.1, e.E_nonneg ((one_lt_div ht).mpr hr).le]

theorem dδ (e : Exterior) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (δ e t) (r * (2 * q e t r - (W e t r + U e t r))) r := by
  have hr₀ := ht.trans hr
  have hf := e.f_pos ((one_lt_div ht).mpr hr)
  refine ((((dA e ht hr).fun_pow 2).fun_mul (df e ht hr)).const_sub 1).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold q W U δ A f Exterior.dip Exterior.U
  field_simp
  ring

theorem dq (e : Exterior) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (q e t) (-(W e t r + U e t r) / r) r := by
  have hr₀ := ht.trans hr
  refine ((dδ e ht hr).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (pow_ne_zero 2 hr₀.ne')).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, q]
  field_simp
  ring

theorem U_bounds (e : Exterior) (ht : 0 < t) (hr : t < r) :
    0 ≤ U e t r ∧ U e t r ≤ 2 * q e t r := by
  obtain ⟨ha, ha'⟩ := A_bounds e ht hr
  have hf := (f_bounds e ht hr).2
  unfold U q δ
  constructor
  · exact div_nonneg (by nlinarith) (sq_nonneg _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by
    linarith [mul_le_of_le_one_right (sq_nonneg (A e t r)) hf.le]) (sq_nonneg _)

theorem q_pos (e : Exterior) (ht : 0 < t) (hr : t < r) : 0 < q e t r :=
  div_pos (δ_bounds e ht hr).1 (sq_pos_of_pos (ht.trans hr))

theorem W_pos (e : Exterior) (ht : 0 < t) (hr : t < r) : 0 < W e t r :=
  div_pos (mul_pos (A_bounds e ht hr).1 (mul_pos ht (e.dip_pos ((one_lt_div ht).mpr hr).le)))
    (pow_pos (ht.trans hr) _)

theorem dW (e : Exterior) (ht : 0 < t) (hr : t < r) :
    DifferentiableAt ℝ (W e t) r ∧ -(3 * W e t r) ≤ r * deriv (W e t) r := by
  have hr₀ := ht.trans hr
  have h := (one_lt_div ht).mpr hr
  have hd := ((dA e ht hr).differentiableAt.hasDerivAt.fun_mul
    (((e.dip_identity h).differentiableAt.hasDerivAt.comp r
      ((hasDerivAt_id' r).div_const t)).const_mul t)).fun_div
      ((hasDerivAt_id' r).fun_pow 3) (pow_ne_zero 3 hr₀.ne')
  change HasDerivAt (W e t) _ r at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, Function.comp_apply]
  have h₁ := A_slope e ht hr
  have h₂ := e.dip_slope h
  have h₃ := e.dip_pos h.le
  have h₄ := (A_bounds e ht hr).1
  unfold W
  field_simp
  linarith only [mul_nonneg h₁ (mul_pos ht (mul_pos h₃ hr₀)).le,
    mul_nonneg h₂ (mul_pos h₄ hr₀).le]

theorem dU (e : Exterior) (ht : 0 < t) (hr : t < r) :
    DifferentiableAt ℝ (U e t) r ∧ r * deriv (U e t) r ≤ 0 := by
  have hr₀ := ht.trans hr
  have hd := ((((dA e ht hr).differentiableAt.hasDerivAt.fun_pow 2).const_sub 1).const_mul 2
    ).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr₀.ne')
  change HasDerivAt (U e t) _ r at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h₁ := A_slope e ht hr
  obtain ⟨ha, ha'⟩ := A_bounds e ht hr
  field_simp
  nlinarith [mul_nonneg (mul_pos ha hr₀).le h₁]

theorem q_anti (e : Exterior) (ht : 0 < t) : AntitoneOn (q e t) (Ioi t) := by
  apply anti_of_deriv (convex_Ioi t)
  intro x hx
  exact ⟨_, dq e ht hx, div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_nonneg (W_pos e ht hx).le (U_bounds e ht hx).1)) (ht.trans hx).le⟩

/-- W − 3q increases. If positive anywhere, q would fall by a fixed
amount per unit of log radius thereafter, contradicting positivity. -/
theorem W_upper (e : Exterior) (ht : 0 < t) (hr : t < r) : W e t r ≤ 3 * q e t r := by
  have hm : MonotoneOn (fun x => W e t x - 3 * q e t x) (Ioi t) := by
    apply mono_of_deriv (convex_Ioi t)
    intro x hx
    obtain ⟨hd, hs⟩ := dW e ht hx
    refine ⟨_, hd.hasDerivAt.fun_sub ((dq e ht hx).const_mul 3), ?_⟩
    have hx₀ := ht.trans hx
    field_simp
    linarith [(U_bounds e ht hx).1]
  by_contra! h
  let c := W e t r - 3 * q e t r
  have hc : 0 < c := sub_pos.mpr h
  have ha : AntitoneOn (fun x => q e t x + c * log x) (Ici r) := by
    apply anti_of_deriv (convex_Ici r)
    intro x hx
    have h₀ := hr.trans_le hx
    have hx₀ := ht.trans h₀
    have he : c ≤ W e t x - 3 * q e t x := hm hr h₀ hx
    refine ⟨_, (dq e ht h₀).fun_add ((hasDerivAt_log hx₀.ne').const_mul c), ?_⟩
    field_simp
    linarith [(U_bounds e ht h₀).1, q_pos e ht h₀]
  obtain ⟨x, hx, hx'⟩ := ((eventually_ge_atTop r).and
    (tendsto_log_atTop.eventually (eventually_gt_atTop ((q e t r + c * log r) / c)))).exists
  have he := ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only at he
  linarith [q_pos e ht (hr.trans_le hx), (div_lt_iff₀ hc).mp hx']

theorem V_bound (e : Exterior) (ht : 0 < t) (hr : t < r) : |V e t r| ≤ 3 * q e t r := by
  obtain ⟨hf, hf'⟩ := f_bounds e ht hr
  obtain ⟨hu, hu'⟩ := U_bounds e ht hr
  rw [V, abs_mul, abs_of_pos hf]
  refine (mul_le_of_le_one_left (abs_nonneg _) hf'.le).trans ?_
  rw [abs_le]
  constructor <;> linarith [W_pos e ht hr, W_upper e ht hr, q_pos e ht hr]

theorem potential (e : Exterior) (ht : 0 < t) (hr : t < r) :
    deriv (thermal e t) r / r =
      V e t r / thermal e t r - f e t r * deriv (A e t) r / r := by
  have hr₀ := ht.trans hr
  have hu := (one_lt_div ht).mpr hr
  have hf := e.f_pos hu
  have ha := e.A_pos hu.le
  have hd := (e.dg hu).comp r ((hasDerivAt_id' r).div_const t)
  change HasDerivAt (thermal e t) _ r at hd
  rw [hd.deriv, (dA e ht hr).deriv]
  unfold V W U q δ A f thermal Exterior.g Exterior.dip Exterior.U
  field_simp
  ring

/-- A primitive for the variation estimate, with the sign chosen so
that J decreases. It handles the factor f without any control of f'. -/
def J (e : Exterior) (t r : ℝ) :=
  14 * q e t r - W e t r + U e t r - 3 * (q e t r * δ e t r) +
    3 * (q e t r * f e t r)

theorem J_bounds (e : Exterior) (ht : 0 < t) (hr : t < r) :
    J e t r ∈ Icc 0 (19 * q e t r) := by
  have hq := q_pos e ht hr
  obtain ⟨hf, hf'⟩ := f_bounds e ht hr
  obtain ⟨hu, hu'⟩ := U_bounds e ht hr
  obtain ⟨hd, hd', _⟩ := δ_bounds e ht hr
  unfold J
  constructor
  · linarith [W_upper e ht hr, mul_le_of_le_one_right hq.le hd', mul_pos hq hf]
  · linarith [W_pos e ht hr, mul_le_of_le_one_right hq.le hf'.le, mul_pos hq hd]

private theorem variation_algebra {w u d x F W₁ U₁ F₁ : ℝ}
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hd₀ : 0 ≤ d) (hd : d ≤ 1) (hf : F ∈ Icc (0:ℝ) 1)
    (hv : |w + u - 2 * x| ≤ 3 * x)
    (hw' : -(3 * w) ≤ W₁) (hu' : U₁ ≤ 0) (hf' : F₁ ≤ d) :
    |F₁ * (w + u - 2 * x) + F * (W₁ + U₁ + 2 * (w + u))| ≤
      -(14 * (-(w + u)) - W₁ + U₁ - 3 * (2 * x * d - 2 * (w + u) * d) +
        3 * (-(w + u) * F + x * F₁)) := by
  have h₁ : |F₁| ≤ 2 * d - F₁ := by
    rw [abs_le]; constructor <;> linarith
  have h₂ : |W₁ + U₁ + 2 * (w + u)| ≤ W₁ - U₁ + 8 * (w + u) := by
    rw [abs_le]; constructor <;> linarith
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hf.1]
  have h₃ := mul_le_mul h₁ hv (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have h₄ := (mul_le_of_le_one_left (abs_nonneg _) hf.2).trans h₂
  linarith only [h₃, h₄, mul_nonneg (add_nonneg hw hu) hf.1,
    mul_le_of_le_one_right (add_nonneg hw hu) hd]

theorem variation (e : Exterior) (ht : 0 < t) (hr : t < r) :
    DifferentiableAt ℝ (V e t) r ∧ DifferentiableAt ℝ (J e t) r ∧
    |deriv (V e t) r| ≤ -deriv (J e t) r := by
  have hr₀ := ht.trans hr
  have hq := dq e ht hr
  have hf := (df e ht hr).differentiableAt.hasDerivAt
  have hw := (dW e ht hr).1.hasDerivAt
  have hu := (dU e ht hr).1.hasDerivAt
  have hv := hf.fun_mul ((hw.fun_add hu).fun_sub (hq.const_mul 2))
  have hj := ((((hq.const_mul 14).fun_sub hw).fun_add hu).fun_sub
    ((hq.fun_mul (dδ e ht hr)).const_mul 3)).fun_add ((hq.fun_mul hf).const_mul 3)
  change HasDerivAt (V e t) _ r at hv
  change HasDerivAt (J e t) _ r at hj
  refine ⟨hv.differentiableAt, hj.differentiableAt, ?_⟩
  have h₁ := (W_pos e ht hr).le
  obtain ⟨h₂, h₃⟩ := U_bounds e ht hr
  obtain ⟨h₄, h₅, _⟩ := δ_bounds e ht hr
  have h₆ := (q_pos e ht hr).le
  have h₇ := Ioo_subset_Icc_self (f_bounds e ht hr)
  have h₈ : |W e t r + U e t r - 2 * q e t r| ≤ 3 * q e t r := by
    rw [abs_le]; constructor <;> linarith [W_upper e ht hr]
  have h := variation_algebra h₁ h₂ h₄.le h₅ h₇ h₈
    (dW e ht hr).2 (dU e ht hr).2 (f_slope e ht hr)
  rw [hv.deriv, hj.deriv, ← mul_le_mul_iff_right₀ hr₀, ← abs_of_pos hr₀, ← abs_mul, abs_of_pos hr₀]
  apply le_trans _ (le_trans h _)
  · apply le_of_eq
    congr 1
    field_simp
    ring
  · apply le_of_eq
    unfold q
    field_simp
    ring

end Transfer.Far
end HawkingRadiation
