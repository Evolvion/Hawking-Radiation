import HawkingRadiation.WallGainPrefix

/-!
# The comparison tail

Once the adjusted energy is at most b, the scalar field satisfies
z²u² ≤ b + g². Substituting this into the signed derivative gives
a tail bound whose primitive is polynomial in 1/z.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
namespace Gain
open Transfer

def tailPoly (m b q : ℝ) : ℝ :=
  3*q - 2*m*q^2 - (1+b)*(q^3-m*q^4) + 3/2*m*q^4 - 11/5*m^2*q^5 + 2/3*m^3*q^6

def tailArea (m b z : ℝ) : ℝ := tailPoly m b z⁻¹

variable {x z b : ℝ}

theorem dtail (m b : ℝ) (hz : 0 < z) :
    HasDerivAt (tailArea m b)
      (-((3-4*m/z)*(1-(b+schwarzschild m z^2)/z^2)/z^2)) z := by
  have h := (hasDerivAt_id' z).inv hz.ne'
  refine ((((((h.const_mul 3).fun_sub ((h.fun_pow 2).const_mul (2*m))).fun_sub
    (((h.fun_pow 3).fun_sub ((h.fun_pow 4).const_mul m)).const_mul (1+b))).fun_add
    ((h.fun_pow 4).const_mul (3/2*m))).fun_sub ((h.fun_pow 5).const_mul (11/5*m^2))).fun_add
    ((h.fun_pow 6).const_mul (2/3*m^3))).congr_deriv ?_
  unfold schwarzschild
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.inv_apply]
  field_simp
  ring

theorem tail_limit (m b : ℝ) : Tendsto (tailArea m b) atTop (𝓝 0) := by
  have hc : Continuous (tailPoly m b) := by unfold tailPoly; fun_prop
  have he : tailPoly m b 0 = 0 := by norm_num [tailPoly]
  rw [← he]
  exact (hc.tendsto 0).comp tendsto_inv_atTop_zero

variable {w : Wave (schwarzschild (0.65*x)) 1 (Ioi (0.65*x))}

theorem adjusted_anti (hx : 0 < x) (hw : Reflecting w x) :
    AntitoneOn (Schwarzschild.adjusted w) (Ici x) := by
  have ha : 0.65*x < x := by linarith
  apply anti_of_deriv (convex_Ici x)
  intro r hr
  refine ⟨_, Schwarzschild.dadjusted w (by positivity) zero_lt_one (ha.trans_le hr), ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (Schwarzschild.weight_nonneg w hw (by positivity) ha (by linarith) hr)

theorem tail_field (hx : 0 < x) (hw : Reflecting w x) (hz : x ≤ z)
    (hb : Schwarzschild.adjusted w z ≤ b) :
    w.u z^2 ≤ (b+schwarzschild (0.65*x) z^2)/z^2 := by
  have ha : 0.65*x < x := by linarith
  have hg := Schwarzschild.speed (m := 0.65*x) (by positivity)
  have hp := hg.pos (ha.trans_le hz)
  have hz₀ := hx.trans_le hz
  have hu : 0 ≤ 1 - w.u z^2 := by linarith [hw.field_le_one hg ha hz, sq_nonneg (w.v z)]
  have he := mul_nonneg (show 0 ≤ 0.65*x*schwarzschild (0.65*x) z/z by positivity) hu
  rw [le_div_iff₀ (sq_pos_of_pos hz₀)]
  unfold Schwarzschild.adjusted Wave.freeEnergy Wave.Y at hb
  linarith only [he, hb, sq_nonneg (w.Z z)]

theorem adjusted_tail (hx : 0 < x) (hw : Reflecting w x) (hx' : x ≤ 7/5)
    (hb : Schwarzschild.adjusted w (7/5) ≤ b)
    {d : ℝ} (hd : Tendsto (Schwarzschild.adjusted w) atTop (𝓝 d)) :
    d ≤ b - 0.65*x*tailArea (0.65*x) b (7/5) := by
  have hm : AntitoneOn (fun r => Schwarzschild.adjusted w r - 0.65*x*tailArea (0.65*x) b r)
      (Ici (7/5)) := by
    apply anti_of_deriv (convex_Ici _)
    intro r hr
    have hr' := hx'.trans hr
    have hr₀ := hx.trans_le hr'
    have h : 0.65*x < r := lt_of_lt_of_le (by linarith) hr'
    have hh := tail_field hx hw hr' ((adjusted_anti hx hw hx' hr' hr).trans hb)
    refine ⟨_, (Schwarzschild.dadjusted w (by positivity) zero_lt_one h).fun_sub
      ((dtail _ b hr₀).const_mul (0.65*x)), ?_⟩
    have hf : 0 ≤ 3 - 4*(0.65*x)/r :=
      sub_nonneg.mpr ((div_le_iff₀ hr₀).mpr (by linarith))
    unfold Schwarzschild.weight
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_nonpos_iff]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) hf) (sq_nonneg _)) (by positivity)
  have hl := hd.sub ((tail_limit (0.65*x) b).const_mul (0.65*x))
  rw [mul_zero, sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (7/5)] with r hr
  exact (hm (mem_Ici.mpr le_rfl) hr hr).trans (sub_le_sub hb le_rfl)

end Gain

end HawkingRadiation.Uniform.ColdWall
