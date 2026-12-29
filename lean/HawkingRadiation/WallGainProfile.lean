import HawkingRadiation.ColdWallData

/-!
# An analytic comparison on the Schwarzschild prefix

Write x = ka for the dimensionless wall, z = kr for radius and y = x/z.
Two polynomial flux barriers control the field on x ≤ z ≤ 7/5.
The first, B, secures positivity. The second, V, bounds the logarithmic
derivative and admits the elementary primitive z² U(y)/2.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
namespace Gain
open Transfer

def B (y : ℝ) : ℝ := 1/3+13/40*y+169/140*y^2-1567/840*y^3
def B' (y : ℝ) : ℝ := 13/40+169/70*y-1567/280*y^2

theorem dB (y : ℝ) : HasDerivAt B (B' y) y := by
  have h := hasDerivAt_id' y
  refine ((((hasDerivAt_const y (1/3 : ℝ)).fun_add
      (h.const_mul (13/40 : ℝ))).fun_add
      ((h.fun_pow 2).const_mul (169/140 : ℝ))).fun_sub
      ((h.fun_pow 3).const_mul (1567/840 : ℝ))).congr_deriv ?_
  unfold B'
  norm_num
  ring

def U (y : ℝ) : ℝ := 1/3+13/12*y+7/12*y^2-23/4*y^3+15/4*y^4
def U' (y : ℝ) : ℝ := 13/12+7/6*y-69/4*y^2+15*y^3

theorem dU (y : ℝ) : HasDerivAt U (U' y) y := by
  have h := hasDerivAt_id' y
  refine (((((hasDerivAt_const y (1/3 : ℝ)).fun_add
      (h.const_mul (13/12 : ℝ))).fun_add
      ((h.fun_pow 2).const_mul (7/12 : ℝ))).fun_sub
      ((h.fun_pow 3).const_mul (23/4 : ℝ))).fun_add
      ((h.fun_pow 4).const_mul (15/4 : ℝ))).congr_deriv ?_
  unfold U'
  norm_num
  ring

def V (y : ℝ) : ℝ := 1/3+13/40*y-169/480*y^2+23/8*y^3-899/160*y^4+39/16*y^5
def V' (y : ℝ) : ℝ := 13/40-169/240*y+69/8*y^2-899/40*y^3+195/16*y^4

theorem dV (y : ℝ) : HasDerivAt V (V' y) y := by
  have h := hasDerivAt_id' y
  refine ((((((hasDerivAt_const y (1/3 : ℝ)).fun_add
      (h.const_mul (13/40 : ℝ))).fun_sub
      ((h.fun_pow 2).const_mul (169/480 : ℝ))).fun_add
      ((h.fun_pow 3).const_mul (23/8 : ℝ))).fun_sub
      ((h.fun_pow 4).const_mul (899/160 : ℝ))).fun_add
      ((h.fun_pow 5).const_mul (39/16 : ℝ))).congr_deriv ?_
  unfold V'
  norm_num
  ring

def T (y : ℝ) : ℝ := 1/3+13/24*y+23/8*y^3-15/4*y^4

variable {x y z : ℝ}

theorem B_le (hy : y ∈ Icc (0:ℝ) 1) : B y ≤ 1 - 0.65*y := by
  rw [← sub_nonneg, show 1 - 0.65*y - B y = 2/3-39/40*y-169/140*y^2+1567/840*y^3 by unfold B; ring]
  have hy₀ := hy.1
  have hy₁ := sub_nonneg.mpr hy.2
  rcases le_total y (2/3) with h | h
  · have := sub_nonneg.mpr h
    rw [show 2/3-39/40*y-169/140*y^2+1567/840*y^3 =
        9/4*(2/3-y)^3 +
        729/160*y*(2/3-y)^2 +
        309/560*y^2*(2/3-y) +
        373/3360*y^3 by ring]
    positivity
  · have := sub_nonneg.mpr h
    rw [show 2/3-39/40*y-169/140*y^2+1567/840*y^3 =
        373/420*(1-y)^3 +
        501/280*(y-2/3)*(1-y)^2 +
        297/35*(y-2/3)^2*(1-y) +
        189/20*(y-2/3)^3 by ring]
    positivity

theorem U_le (hy : y ∈ Icc (0:ℝ) 1) : U y ≤ 3/4 := by
  rw [← sub_nonneg, show 3/4 - U y = 5/12-13/12*y-7/12*y^2+23/4*y^3-15/4*y^4 by unfold U; ring]
  have hy₀ := hy.1
  have hy₁ := sub_nonneg.mpr hy.2
  rcases le_total y (2/3) with h | h
  · have := sub_nonneg.mpr h
    rw [show 5/12-13/12*y-7/12*y^2+23/4*y^3-15/4*y^4 =
        135/64*(2/3-y)^4 +
        153/32*y*(2/3-y)^3 +
        3/8*y^2*(2/3-y)^2 +
        111/32*y^3*(2/3-y) +
        129/64*y^4 by ring]
    positivity
  · have := sub_nonneg.mpr h
    rw [show 5/12-13/12*y-7/12*y^2+23/4*y^3-15/4*y^4 =
        129/4*(1-y)^4 +
        663/4*(y-2/3)*(1-y)^3 +
        312*(y-2/3)^2*(1-y)^2 +
        243*(y-2/3)^3*(1-y) +
        243/4*(y-2/3)^4 by ring]
    positivity

theorem V_le (hy : y ∈ Icc (0:ℝ) 1) : (1 - 0.65*y)*(3*V y - y*V' y) ≤ 1 := by
  rw [← sub_nonneg, show 1 - (1 - 0.65*y)*(3*V y - y*V' y) =
      y^2*(1859/2400-2197/9600*y-899/160*y^2+27287/3200*y^3-507/160*y^4) by unfold V V'; ring]
  apply mul_nonneg (sq_nonneg _)
  have hy₀ := hy.1
  have hy₁ := sub_nonneg.mpr hy.2
  rcases le_total y (2/3) with h | h
  · have := sub_nonneg.mpr h
    rw [show 1859/2400-2197/9600*y-899/160*y^2+27287/3200*y^3-507/160*y^4 =
        50193/12800*(2/3-y)^4 +
        381771/25600*y*(2/3-y)^3 +
        219357/25600*y^2*(2/3-y)^2 +
        22389/25600*y^3*(2/3-y) +
        3297/25600*y^4 by ring]
    positivity
  · have := sub_nonneg.mpr h
    rw [show 1859/2400-2197/9600*y-899/160*y^2+27287/3200*y^3-507/160*y^4 =
        3297/1600*(1-y)^4 +
        687/128*(y-2/3)*(1-y)^3 +
        97947/3200*(y-2/3)^2*(1-y)^2 +
        85743/1600*(y-2/3)^3*(1-y) +
        3699/160*(y-2/3)^4 by ring]
    positivity

theorem U_nonneg (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ U y := by
  have h := hy.1
  rw [show U y = (1-y)^2 * (1/3+7/4*y+15/4*y^2) by unfold U; ring]
  positivity

theorem T_nonneg (hy : y ∈ Icc (0:ℝ) 1) : 0 ≤ T y := by
  have h := hy.1
  have h' := sub_nonneg.mpr hy.2
  rw [show T y = (1-y)*(1/3+7/8*y+7/8*y^2+15/4*y^3) by unfold T; ring]
  positivity

theorem ratio (hx : 0 < x) (hz : x ≤ z) : x/z ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hx.le (hx.le.trans hz), (div_le_one (hx.trans_le hz)).mpr hz⟩

theorem speed_eq (x z : ℝ) : schwarzschild (0.65*x) z = 1 - 0.65*(x/z) := by
  unfold schwarzschild
  ring

theorem dpowRatio {f : ℝ → ℝ} {a : ℝ} (hz : 0 < z) (n : ℕ)
    (hd : HasDerivAt f a (x/z)) :
    HasDerivAt (fun r => r^(n+1)*f (x/r)) (z^n*((n+1:ℝ)*f (x/z) - x/z*a)) z := by
  refine (((hasDerivAt_id' z).fun_pow (n+1)).fun_mul
    (hd.scomp z ((hasDerivAt_const z x).fun_div (hasDerivAt_id' z) hz.ne'))).congr_deriv ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, smul_eq_mul, pow_succ, Function.comp_apply]
  field_simp
  ring

variable {w : Wave (schwarzschild (0.65*x)) 1 (Ioi (0.65*x))}

theorem velocity_lower (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z) :
    -z ≤ 1 * w.v z / schwarzschild (0.65*x) z := by
  have ha : 0.65*x < x := by linarith
  have hg := Schwarzschild.speed (m := 0.65*x) (by positivity)
  have hm : MonotoneOn (fun r => r^2*w.v r + r^3*B (x/r)) (Ici x) := by
    apply mono_of_deriv (convex_Ici x)
    intro r hr
    have hr₀ := hx.trans_le hr
    have h := ha.trans_le hr
    have hu : w.u r ≤ 1 := by nlinarith [hw.field_le_one hg ha hr, sq_nonneg (w.v r)]
    have hb : 1 ≤ schwarzschild (0.65*x) r*(3*B (x/r)-x/r*B' (x/r)) := by
      have hy : 0 ≤ 1 - x/r := sub_nonneg.mpr (ratio hx hr).2
      rw [speed_eq, ← sub_nonneg,
        show (1 - 0.65*(x/r))*(3*B (x/r)-x/r*B' (x/r)) - 1 =
          2197/2800*(x/r)^2*(1-x/r) by unfold B B'; ring]
      positivity
    refine ⟨_, (w.dflux h).fun_add (dpowRatio hr₀ 2 (dB (x/r))), ?_⟩
    simp only [Nat.cast_ofNat, one_mul]
    have hp := hg.pos h
    generalize x/r = y at hb ⊢
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hu.trans hb))]
  have hh := hm (mem_Ici.mpr le_rfl) hz hz
  dsimp only at hh
  have he : x^2*w.v x + x^3*B (x/x) = 0 := by rw [hw.2, div_self hx.ne']; norm_num [B]
  rw [he] at hh
  have hb : B (x/z) ≤ schwarzschild (0.65*x) z := by rw [speed_eq]; exact B_le (ratio hx hz)
  have hp := hg.pos (ha.trans_le hz)
  have hz₀ := hx.trans_le hz
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hz₀)
  nlinarith only [hh, mul_le_mul_of_nonneg_left hb (pow_nonneg hz₀.le 3)]

theorem field_pos (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z) (hz' : z ≤ 7/5) :
    0 < w.u z := by
  have hm : MonotoneOn (fun r => w.u r + r^2/2) (Ici x) := by
    apply mono_of_deriv (convex_Ici x)
    intro r hr
    have h : 0.65*x < r := lt_of_lt_of_le (by linarith) hr
    refine ⟨_, (w.du h).fun_add (((hasDerivAt_id' r).fun_pow 2).div_const 2), ?_⟩
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [velocity_lower hx hw hr]
  have hh := hm (mem_Ici.mpr le_rfl) hz hz
  dsimp only at hh
  rw [hw.1] at hh
  nlinarith [sq_nonneg x, pow_le_pow_left₀ (hx.le.trans hz) hz' 2]

theorem velocity_nonpos (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z) (hz' : z ≤ 7/5) :
    w.v z ≤ 0 := by
  have ha : 0.65*x < x := by linarith
  have hm : AntitoneOn (fun r => r^2*w.v r) (Icc x (7/5)) := by
    apply anti_of_deriv (convex_Icc _ _)
    intro r hr
    have h := ha.trans_le hr.1
    refine ⟨_, w.dflux h, ?_⟩
    have hp := (Schwarzschild.speed (by positivity)).pos h
    have hu := field_pos hx hw hr.1 hr.2
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hp.le
  have hh := hm (left_mem_Icc.mpr (hz.trans hz')) ⟨hz,hz'⟩ hz
  dsimp only at hh
  rw [hw.2, mul_zero] at hh
  exact nonpos_of_mul_nonpos_right hh (sq_pos_of_pos (hx.trans_le hz))

theorem velocity_upper (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z) (hz' : z ≤ 7/5) :
    1 * w.v z / schwarzschild (0.65*x) z ≤ -z*T (x/z)*w.u z := by
  have ha : 0.65*x < x := by linarith
  have hg := Schwarzschild.speed (m := 0.65*x) (by positivity)
  have he (r : ℝ) : V (x/r) = schwarzschild (0.65*x) r*T (x/r) := by
    rw [speed_eq]; unfold T V; ring
  have hm : AntitoneOn (fun r => r^2*w.v r + r^3*V (x/r)*w.u r) (Icc x (7/5)) := by
    apply anti_of_deriv (convex_Icc _ _)
    intro r hr
    have hr₀ := hx.trans_le hr.1
    have h := ha.trans_le hr.1
    have hp := hg.pos h
    have hu := field_pos hx hw hr.1 hr.2
    have hy := ratio hx hr.1
    have hv : V (x/r) ≥ 0 := by rw [he]; exact mul_nonneg hp.le (T_nonneg hy)
    have hv' : schwarzschild (0.65*x) r*(3*V (x/r)-x/r*V' (x/r)) ≤ 1 := by
      rw [speed_eq]; exact V_le hy
    refine ⟨_, (w.dflux h).fun_add ((dpowRatio hr₀ 2 (dV (x/r))).fun_mul (w.du h)), ?_⟩
    simp only [Nat.cast_ofNat, one_mul]
    generalize x/r = y at hv hv' ⊢
    field_simp
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hr₀.le 3) hv)
      (velocity_nonpos hx hw hr.1 hr.2),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg r) hu.le) (sub_nonpos.mpr hv')]
  have hh := hm (left_mem_Icc.mpr (hz.trans hz')) ⟨hz,hz'⟩ hz
  dsimp only at hh
  have hh₀ : x^2*w.v x + x^3*V (x/x)*w.u x = 0 := by
    rw [hw.2, div_self hx.ne']; norm_num [V]
  rw [hh₀, he] at hh
  rw [div_le_iff₀ (hg.pos (ha.trans_le hz))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (hx.trans_le hz))
  linarith only [hh]

def H (x z : ℝ) : ℝ := z^2*U (x/z)
def cubic (h : ℝ) : ℝ := 1 - h + h^2/2 - 0.11*h^3

theorem dH (x : ℝ) (hz : 0 < z) : HasDerivAt (H x) (2*z*T (x/z)) z := by
  refine (dpowRatio hz 1 (dU (x/z))).congr_deriv ?_
  unfold U U' T
  norm_num
  ring

theorem cubic_bound (hy : y ∈ Icc (0:ℝ) (3/2)) : 1 ≤ cubic y * exp y := by
  have hm : MonotoneOn (fun h => cubic h * exp h) (Icc (0:ℝ) (3/2)) := by
    apply mono_of_deriv (convex_Icc _ _)
    intro r hr
    have h := hasDerivAt_id' r
    have hd : HasDerivAt cubic (-1 + r - 0.33*r^2) r := by
      refine (((h.const_sub 1).fun_add ((h.fun_pow 2).div_const 2)).fun_sub
        ((h.fun_pow 3).const_mul 0.11)).congr_deriv ?_
      norm_num
      ring
    refine ⟨_, hd.fun_mul (Real.hasDerivAt_exp r), ?_⟩
    have hh : 0 ≤ 0.17-0.11*r := by linarith only [hr.2]
    unfold cubic
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg r) hh) (exp_pos r).le]
  have hh := hm (left_mem_Icc.mpr (hy.1.trans hy.2)) hy hy.1
  simpa [cubic] using hh

theorem field_upper (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z) (hz' : z ≤ 7/5) :
    w.u z^2 ≤ cubic (H x z) := by
  have hm : AntitoneOn (fun r => w.u r ^ 2 * exp (H x r)) (Icc x (7/5)) := by
    apply anti_of_deriv (convex_Icc _ _)
    intro r hr
    have h : 0.65*x < r := lt_of_lt_of_le (by linarith) hr.1
    have hu := field_pos hx hw hr.1 hr.2
    have hv := velocity_upper hx hw hr.1 hr.2
    refine ⟨_, ((w.du h).fun_pow 2).fun_mul (dH x (hx.trans_le hr.1)).exp, ?_⟩
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hu.le (exp_pos (H x r)).le)]
  have hh := hm (left_mem_Icc.mpr (hz.trans hz')) ⟨hz,hz'⟩ hz
  dsimp only at hh
  have he : H x x = 0 := by unfold H; rw [div_self hx.ne']; norm_num [U]
  rw [hw.1, he, exp_zero, one_pow, one_mul] at hh
  have hh' : H x z ∈ Icc (0:ℝ) (3/2) := by
    refine ⟨mul_nonneg (sq_nonneg _) (U_nonneg (ratio hx hz)), ?_⟩
    exact (mul_le_mul (pow_le_pow_left₀ (hx.le.trans hz) hz' 2) (U_le (ratio hx hz))
      (U_nonneg (ratio hx hz)) (sq_nonneg _)).trans (by norm_num)
  exact le_of_mul_le_mul_right (hh.trans (cubic_bound hh')) (exp_pos _)

def lowerWeight (x z : ℝ) : ℝ :=
  (3-2.6*(x/z)) * (U (x/z) - z^2/2*U (x/z)^2 + 0.11*z^4*U (x/z)^3)

theorem weight_lower (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z) (hz' : z ≤ 7/5) :
    lowerWeight x z ≤ Schwarzschild.weight w z := by
  have hz₀ := hx.trans_le hz
  have h : 0 ≤ 3 - 2.6*(x/z) := by linarith only [(ratio hx hz).2]
  unfold Schwarzschild.weight
  rw [show 4*(0.65*x)/z = 2.6*(x/z) by ring, le_div_iff₀ (sq_pos_of_pos hz₀)]
  refine le_trans (b := (3-2.6*(x/z))*(1-cubic (H x z))) ?_
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (field_upper hx hw hz hz') 1) h)
  exact le_of_eq (by unfold lowerWeight cubic H; ring)

end Gain

end HawkingRadiation.Uniform.ColdWall
