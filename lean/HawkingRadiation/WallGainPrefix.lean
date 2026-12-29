import HawkingRadiation.WallGainProfile

/-!
# An elementary primitive for the comparison density

For a term z^(n−1) L(x/z), integrate each monomial in the ratio x/z.
At degree n this produces a logarithm. The additive constants ensure
the primitive vanishes at the wall.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
namespace Gain
open Transfer

def f0 (y : ℝ) : ℝ := 1-1237/240*y+16/15*y^2+563/60*y^3-131/15*y^4+39/16*y^5
def f0' (y : ℝ) : ℝ := -1237/240+32/15*y+563/20*y^2-524/15*y^3+195/16*y^4

theorem df0 (y : ℝ) : HasDerivAt f0 (f0' y) y := by
  have h := hasDerivAt_id' y
  refine ((((((hasDerivAt_const y (1 : ℝ)).fun_sub
      (h.const_mul (1237/240 : ℝ))).fun_add
      ((h.fun_pow 2).const_mul (16/15 : ℝ))).fun_add
      ((h.fun_pow 3).const_mul (563/60 : ℝ))).fun_sub
      ((h.fun_pow 4).const_mul (131/15 : ℝ))).fun_add
      ((h.fun_pow 5).const_mul (39/16 : ℝ))).congr_deriv ?_
  unfold f0'
  norm_num
  ring

def f1 (y : ℝ) : ℝ := -1/18-169/360*y-2023/1440*y^2+20461/5760*y^3-3193/288*y^4+4213/576*y^5+26071/1440*y^6-18137/640*y^7+2469/160*y^8-195/64*y^9
def f1' (y : ℝ) : ℝ := -169/360-2023/720*y+20461/1920*y^2-3193/72*y^3+21065/576*y^4+26071/240*y^5-126959/640*y^6+2469/20*y^7-1755/64*y^8

theorem df1 (y : ℝ) : HasDerivAt f1 (f1' y) y := by
  have h := hasDerivAt_id' y
  refine ((((((((((hasDerivAt_const y (-1/18 : ℝ)).fun_sub
      (h.const_mul (169/360 : ℝ))).fun_sub
      ((h.fun_pow 2).const_mul (2023/1440 : ℝ))).fun_add
      ((h.fun_pow 3).const_mul (20461/5760 : ℝ))).fun_sub
      ((h.fun_pow 4).const_mul (3193/288 : ℝ))).fun_add
      ((h.fun_pow 5).const_mul (4213/576 : ℝ))).fun_add
      ((h.fun_pow 6).const_mul (26071/1440 : ℝ))).fun_sub
      ((h.fun_pow 7).const_mul (18137/640 : ℝ))).fun_add
      ((h.fun_pow 8).const_mul (2469/160 : ℝ))).fun_sub
      ((h.fun_pow 9).const_mul (195/64 : ℝ))).congr_deriv ?_
  unfold f1'
  norm_num
  ring

def f2 (y : ℝ) : ℝ := 11/4500+5863/216000*y+25069/216000*y^2-17963/192000*y^3-1332991/432000*y^4+3627123467/241920000*y^5-131857/9000*y^6-6773261/864000*y^7+1008953/72000*y^8+866217/64000*y^9-1549999/40000*y^10+412731/12800*y^11-55539/4480*y^12+3861/2048*y^13
def f2' (y : ℝ) : ℝ := 5863/216000+25069/108000*y-17963/64000*y^2-1332991/108000*y^3+3627123467/48384000*y^4-131857/1500*y^5-47412827/864000*y^6+1008953/9000*y^7+7795953/64000*y^8-1549999/4000*y^9+4540041/12800*y^10-166617/1120*y^11+50193/2048*y^12

theorem df2 (y : ℝ) : HasDerivAt f2 (f2' y) y := by
  have h := hasDerivAt_id' y
  refine ((((((((((((((hasDerivAt_const y (11/4500 : ℝ)).fun_add
      (h.const_mul (5863/216000 : ℝ))).fun_add
      ((h.fun_pow 2).const_mul (25069/216000 : ℝ))).fun_sub
      ((h.fun_pow 3).const_mul (17963/192000 : ℝ))).fun_sub
      ((h.fun_pow 4).const_mul (1332991/432000 : ℝ))).fun_add
      ((h.fun_pow 5).const_mul (3627123467/241920000 : ℝ))).fun_sub
      ((h.fun_pow 6).const_mul (131857/9000 : ℝ))).fun_sub
      ((h.fun_pow 7).const_mul (6773261/864000 : ℝ))).fun_add
      ((h.fun_pow 8).const_mul (1008953/72000 : ℝ))).fun_add
      ((h.fun_pow 9).const_mul (866217/64000 : ℝ))).fun_sub
      ((h.fun_pow 10).const_mul (1549999/40000 : ℝ))).fun_add
      ((h.fun_pow 11).const_mul (412731/12800 : ℝ))).fun_sub
      ((h.fun_pow 12).const_mul (55539/4480 : ℝ))).fun_add
      ((h.fun_pow 13).const_mul (3861/2048 : ℝ))).congr_deriv ?_
  unfold f2'
  norm_num
  ring

def logCoeff (x : ℝ) : ℝ := 143/60*x+565/96*x^3-958309/288000*x^5
def prefixArea (x z : ℝ) : ℝ :=
  z * f0 (x/z) + z^3 * f1 (x/z) + z^5 * f2 (x/z) + logCoeff x * log (z/x)

variable {x z : ℝ}

theorem prefix_wall (hx : 0 < x) : prefixArea x x = 0 := by
  unfold prefixArea
  rw [div_self hx.ne']
  norm_num [f0,f1,f2]

theorem dprefix (hx : 0 < x) (hz : 0 < z) : HasDerivAt (prefixArea x) (lowerWeight x z) z := by
  have hd : HasDerivAt (fun r => log (r/x)) (1/z) z := by
    refine (((hasDerivAt_id' z).div_const x).log (by positivity)).congr_deriv ?_
    field_simp
  have h₀ := dpowRatio hz 0 (df0 (x/z))
  simp only [zero_add, Nat.cast_zero, pow_one, pow_zero, one_mul] at h₀
  refine (((h₀.fun_add (dpowRatio hz 2 (df1 (x/z)))).fun_add
    (dpowRatio hz 4 (df2 (x/z)))).fun_add (hd.const_mul (logCoeff x))).congr_deriv ?_
  unfold lowerWeight
  have h : x = (x/z)*z := (div_mul_cancel₀ _ hz.ne').symm
  generalize x/z = y at h ⊢
  rw [h]
  simp only [Nat.cast_ofNat]
  unfold logCoeff
  field_simp
  unfold f0 f0' f1 f1' f2 f2' U
  ring

theorem adjusted_prefix {w : Wave (schwarzschild (0.65*x)) 1 (Ioi (0.65*x))}
    (hx : 0 < x) (hw : Reflecting w x) (hx' : x ≤ 7/5) :
    Schwarzschild.adjusted w (7/5) ≤ x^2 - 0.65*x*prefixArea x (7/5) := by
  have hm : AntitoneOn (fun r => Schwarzschild.adjusted w r + 0.65*x*prefixArea x r)
      (Icc x (7/5)) := by
    apply anti_of_deriv (convex_Icc _ _)
    intro r hr
    have h : 0.65*x < r := lt_of_lt_of_le (by linarith) hr.1
    refine ⟨_, (Schwarzschild.dadjusted w (by positivity) zero_lt_one h).fun_add
      ((dprefix hx (hx.trans_le hr.1)).const_mul (0.65*x)), ?_⟩
    linarith only [mul_le_mul_of_nonneg_left (weight_lower hx hw hr.1 hr.2)
      (show 0 ≤ 0.65*x by positivity)]
  have hh := hm (left_mem_Icc.mpr hx') (right_mem_Icc.mpr hx') hx'
  dsimp only at hh
  rw [Schwarzschild.adjusted_at_wall w hw zero_lt_one, prefix_wall hx, one_mul, mul_zero,
    add_zero] at hh
  exact le_sub_iff_add_le.mpr hh

end Gain

end HawkingRadiation.Uniform.ColdWall
