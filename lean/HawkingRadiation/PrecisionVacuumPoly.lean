import HawkingRadiation.PrecisionGeometryPoly

/-! # A verified primitive correction for the exterior vacuum

The coefficient of yⁿ is the rounded value of Hₙ₊₃ / (n 2ⁿ).
Correctness uses a differential residual on the entire unit interval.
-/
open Set Real
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

def F : Poly := ⟨28,[
  0,10416666666666666666666666667,2854166666666666666666666667,
  1020833333333333333333333333,405133928571428571428571429,169866071428571428571428571,
  73671048280423280423280423,32689377834467120181405896,14745494848033910533910534,
  6734398173200256533589867,3105599370247807747807748,1443342652060691833419106,
  675095416916705979205979,317451265139441221171990,149952589749614516552542,
  71108155887783070687482,33833881923138445963705,16146220744160739277038,
  7725522157378153335850,3705088214088515216503,1780648952048702336535,
  857389127130396449937,413543330295899442015,199775059130660623606,
  96645373931827206604,46815526949958420777,22705093012332100921,
  11024064297257725482,5358091948602508358,2606736685847234175,
  1269330030226319533,618609988888520261,301718058400500837,
  147267470418314672,71930737122031623,35156612395037418,
  17193666034114463,8413648054529897,4119468445078205,
  2018025465938868,989075174539227,484996467352209,
  237927501527431,116771908418966,57333872169233,
  28161475048617,13837681804904,6801867382645,
  3344593625363,1645139879453,809470157610,
  398411621232,196151309380,96599235001,
  47585528259,23447176492,11556241446,
  5697039347,2809213503,1385542131,
  683519489,337267988,166452157,
  82165780,40567393,20032963,
  9894476,4887847,2415001,
  1193411,589839,291572,
  144153,71280,35251,
  17436,8625,4267,
  2112,1045,517 ]⟩

namespace Vacuum
open Poly

def residue := C 6*(C 2-X)*(C 8-C 5*X)*F.diff +
  C 6*X*(C 2-X)*(C 2-X)*F.diff.diff - C 100 + C 44*X

theorem residual_checked : residue.small 18 = true := by decide +kernel

theorem slope_checked : F.diff.bounded 23 10 = true := by decide +kernel

theorem F_zero : F.eval 0 = 0 := by
  rw [Poly.eval,show horner 0 F.coeff = (0:ℤ) + (0:ℝ)*horner 0 F.coeff.tail by rfl]
  simp

def Q (v : ℝ) :=
  v+v^2/2+v^3/3-11/6*v^4+(1-v)*v^4*2*F.diff.eval (2*v)+log (1-v)

theorem Q_zero : Q 0 = 0 := by simp [Q]

theorem dQ {v : ℝ} (hv : v ≤ 1/2) :
    HasDerivAt Q (v^3/(12*(1-v))*residue.eval (2*v)) v := by
  have hh : 0 < 1-v := by linarith
  have h := hasDerivAt_id' v
  have hu := F.diff.deriv (2*v)
  have he := (hu.scomp v (h.const_mul 2))
  refine (((((h.fun_add ((h.fun_pow 2).div_const 2)).fun_add ((h.fun_pow 3).div_const 3)).fun_sub
    ((h.fun_pow 4).const_mul (11/6))).fun_add
    ((((h.const_sub 1).fun_mul (h.fun_pow 4)).mul_const 2).fun_mul he)).fun_add
    ((h.const_sub 1).log hh.ne')).congr_deriv ?_
  simp only [residue,eval_add,eval_sub,eval_mul,eval_C,eval_X,Function.comp_apply,
    smul_eq_mul,Nat.cast_ofNat,Int.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

theorem Q_bound {v : ℝ} (hv : v ∈ Icc (0:ℝ) (1/2)) :
    |Q v| ≤ v^4/10^18 := by
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) v) := (dQ (hx.2.trans hv.2)).hasDerivWithinAt
    (s := Icc 0 v)
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) v) :
      ‖x^3/(12*(1-x))*residue.eval (2*x)‖ ≤ v^3/10^18 := by
    have hh := hx.2.trans hv.2
    have hn := hx.1
    have hx' : 1 ≤ 12*(1-x) := by linarith
    have ht := small_spec residual_checked (show |2*x| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg (by positivity)
      (zero_le_one.trans hx'))]
    have hl := (div_le_self (show 0 ≤ x^3 by positivity) hx').trans
      (pow_le_pow_left₀ hn hx.2 _)
    exact (mul_le_mul hl ht (abs_nonneg _) (by have := hv.1; positivity)).trans_eq (by ring)
  have he := (convex_Icc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hv.1) (right_mem_Icc.mpr hv.1)
  rw [Q_zero,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_of_nonneg hv.1] at he
  exact he.trans_eq (by ring)

end Vacuum
end HawkingRadiation.Precision.Harmonic
