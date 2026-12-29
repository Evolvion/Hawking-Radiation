import HawkingRadiation.WallGainTail

/-!
# Rational lower certificate for the wall gain

A Padé lower bound for log((7/5)/x) reduces the last comparison to a
degree-21 polynomial. Its certificate is a positive sum of powers of x
and 3/4−x. Beyond 3/4 the desired cubic lower bound is nonpositive.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
namespace Gain

def Lnum (x : ℝ) : ℝ := 7546/125+2646/25*x-378/5*x^2-22*x^3
def Lnum' (x : ℝ) : ℝ := 2646/25-756/5*x-66*x^2

theorem dLnum (x : ℝ) : HasDerivAt Lnum (Lnum' x) x := by
  have h := hasDerivAt_id' x
  refine ((((hasDerivAt_const x (7546/125 : ℝ)).fun_add
      (h.const_mul (2646/25 : ℝ))).fun_sub
      ((h.fun_pow 2).const_mul (378/5 : ℝ))).fun_sub
      ((h.fun_pow 3).const_mul (22 : ℝ))).congr_deriv ?_
  unfold Lnum'
  norm_num
  ring

def Lden (x : ℝ) : ℝ := 2058/125+2646/25*x+378/5*x^2+6*x^3
def Lden' (x : ℝ) : ℝ := 2646/25+756/5*x+18*x^2

theorem dLden (x : ℝ) : HasDerivAt Lden (Lden' x) x := by
  have h := hasDerivAt_id' x
  refine ((((hasDerivAt_const x (2058/125 : ℝ)).fun_add
      (h.const_mul (2646/25 : ℝ))).fun_add
      ((h.fun_pow 2).const_mul (378/5 : ℝ))).fun_add
      ((h.fun_pow 3).const_mul (6 : ℝ))).congr_deriv ?_
  unfold Lden'
  norm_num
  ring

variable {x : ℝ}

theorem Lden_pos (hx : 0 < x) : 0 < Lden x := by unfold Lden; positivity

theorem log_lower (hx : 0 < x) (hx' : x ≤ 7/5) :
    Lnum x / Lden x ≤ log ((7/5) / x) := by
  have hm : AntitoneOn (fun s => log ((7/5)/s) - Lnum s / Lden s) (Ioi 0) := by
    apply Transfer.anti_of_deriv (convex_Ioi _)
    intro s hs
    have hs₀ : 0 < s := hs
    have hd : HasDerivAt (fun r : ℝ => log ((7/5)/r)) (-1/s) s := by
      refine (((hasDerivAt_const s ((7:ℝ)/5)).fun_div (hasDerivAt_id' s) hs₀.ne').log
        (by positivity)).congr_deriv ?_
      field_simp
      ring
    have hp := Lden_pos hs₀
    refine ⟨_, hd.fun_sub ((dLnum s).fun_div (dLden s) hp.ne'), ?_⟩
    field_simp
    unfold Lnum Lnum' Lden Lden'
    linarith only [show 0 ≤ (7/5-s)^6 by positivity]
  have hh := hm hx (show (7:ℝ)/5 ∈ Ioi 0 by norm_num) hx'
  dsimp only at hh
  have he : Lnum (7/5) = 0 := by norm_num [Lnum]
  rw [div_self (by norm_num : (7:ℝ)/5 ≠ 0), log_one, he, zero_div, sub_zero] at hh
  exact sub_nonneg.mp hh

def target (x : ℝ) : ℝ := 1 + 1.95*x + 4.5*x^2 - 12.5*x^3

theorem small_of_pos (h : 0 < target x) : x ≤ 3/4 := by
  by_contra! h'
  have hh : 0 < x - 3/4 := sub_pos.mpr h'
  unfold target at h
  linarith only [h, hh, sq_nonneg (x-3/4), pow_pos hh 3]

theorem logCoeff_nonneg (hx : 0 < x) (hx' : x ≤ 3/4) : 0 ≤ logCoeff x := by
  have he : 0 ≤ 565/96 - 958309/288000*x^2 := by
    linarith only [pow_le_pow_left₀ hx.le hx' 2]
  unfold logCoeff
  linarith only [hx, mul_nonneg (pow_nonneg hx.le 3) he]

def ordinary (x : ℝ) : ℝ :=
  (7/5) * f0 (x/(7/5)) + (7/5)^3 * f1 (x/(7/5)) + (7/5)^5 * f2 (x/(7/5))

def candidate (x : ℝ) : ℝ := ordinary x + logCoeff x * (Lnum x / Lden x)

theorem candidate_le (hx : 0 < x) (hx' : x ≤ 3/4) :
    candidate x ≤ prefixArea x (7/5) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_lower hx (by linarith))
    (logCoeff_nonneg hx hx'))

def estimate (x p : ℝ) : ℝ :=
  1 + (x^2 - 0.65*x*p - 0.65*x*tailArea (0.65*x) (x^2 - 0.65*x*p) (7/5))

theorem estimate_anti (hx : 0 < x) (hx' : x ≤ 3/4) : Antitone (estimate x) := by
  intro a b hab
  have hp : 0 ≤ 1 + (0.65*x)/(7/5)^3*(1 - 0.65*x/(7/5)) := by
    have : 0 ≤ 1 - 0.65*x/(7/5) := by linarith
    positivity
  rw [← sub_nonneg, show estimate x a - estimate x b =
      (0.65*x)*(1 + (0.65*x)/(7/5)^3*(1 - 0.65*x/(7/5)))*(b-a) by
    unfold estimate tailArea tailPoly; ring]
  exact mul_nonneg (mul_nonneg (by positivity) hp) (sub_nonneg.mpr hab)

set_option maxHeartbeats 1600000 in
theorem certificate (hx : 0 < x) (hx' : x ≤ 3/4) :
    target x * estimate x (candidate x) ≤ 1 := by
  have hp := Lden_pos hx
  have hs : 0 ≤ 3/4-x := sub_nonneg.mpr hx'
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ hp
  rw [show (1-target x*estimate x (candidate x))*Lden x =
      x*(20099156320256/4805419921875*(3/4-x)^8 +
        12957073416870784/168189697265625*x*(3/4-x)^7 +
        21506530711977424/130814208984375*x^2*(3/4-x)^6 +
        25814380144279742651/8241295166015625*x^3*(3/4-x)^5 +
        2526234572338200186983/369210023437500000*x^4*(3/4-x)^4 +
        3451711734851007673/2756768175000000*x^5*(3/4-x)^3 +
        36116447154268602338046733/11578426335000000000000*x^6*(3/4-x)^2 +
        21255484509311362078520419/46313705340000000000000*x^7*(3/4-x) +
        79744071066857685353516552646019/43378280943943680000000000000*x^8 +
        199702282206169657113329/63470735720448000000*x^8*(3/4-x) +
        11158710813981245296717/4760305179033600000*x^9*(3/4-x) +
        377414788216432164549/52892279767040000*x^9*(3/4-x)^2 +
        20353088531679503717/23801525895168000*x^11*(3/4-x) +
        3191034888143482601/396692098252800*x^12*(3/4-x) +
        276874291334912869/208263351582720*x^14 +
        810434801124518736673/522491096450727936*x^15 +
        67361721041632898855/43540924704227328*x^15*(3/4-x) +
        188700271014252075/3628410392018944*x^16*(3/4-x) +
        2810338117403870625/14513641568075776*x^18 +
        203382181089140625/3628410392018944*x^18*(3/4-x) +
        546731173828125/907102598004736*x^20 +
        1242570849609375/1814205196009472*x^21) by
        unfold target estimate tailArea tailPoly candidate
        field_simp
        unfold Lden Lnum logCoeff ordinary f0 f1 f2
        ring]
  positivity

end Gain

end HawkingRadiation.Uniform.ColdWall
