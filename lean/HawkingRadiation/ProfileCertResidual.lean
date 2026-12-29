import HawkingRadiation.ProfileCertLocal

/-! # Conversion of packed residual tests to real estimates -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert

theorem cast_amount (i : ℤ) : (i:ℝ) = D * unit i := (mul_div_cancel₀ _ D_ne).symm

namespace Panel
open Block Series

variable {p : Panel} {b : Box} {z : Bool} {y : ℝ}

private theorem rescale {v : Block} {a : ℤ} {r : ℝ} (n : ℕ) {R E : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (ht : small v a = true) (hv : v.valid bits y r)
    (hr : r = D^n * R) (ha : (a:ℝ) = D^n*E) : |R| ≤ E*δ := by
  have h := small_spec hv hy ht
  rw [hr,ha,abs_mul,abs_of_pos (pow_pos D_pos n),mul_assoc] at h
  exact le_of_mul_le_mul_left h (pow_pos D_pos n)

private theorem data (q : List ℤ) : (ofList bits q).valid bits y (D * poly q y) := by
  rw [D_mul_poly]
  exact valid_list ..

private theorem slope (q : List ℤ) :
    (ofList bits (Series.diff q)).valid bits y (D * deriv (poly q) y) := by
  rw [D_mul_deriv]
  exact valid_list ..

private theorem xdata (p : Panel) :
    (ofList bits [p.l,p.h]).valid bits y (D * p.real.x y) := by
  have hm := valid_list bits y [p.l,p.h]
  rw [show val y [p.l,p.h] = D * p.real.x y by
    simp only [val,mul_zero,add_zero,cast_amount p.l,cast_amount p.h,real,Trial.x];ring] at hm
  exact hm

private theorem rdata (hr : p.r*S = b.c*S+b.d*p.l) (hd : p.dr*S = b.d*p.h) :
    (ofList bits [p.r,p.dr]).valid bits y (D * b.real.r (p.real.x y)) := by
  have hm := valid_list bits y [p.r,p.dr]
  have hr' := congrArg (fun a : ℤ => (a:ℝ)) hr
  have hd' := congrArg (fun a : ℤ => (a:ℝ)) hd
  push_cast at hr' hd'
  rw [show (S:ℝ) = D by rfl,cast_amount b.c,cast_amount b.d,cast_amount p.l] at hr'
  rw [show (S:ℝ) = D by rfl,cast_amount b.d,cast_amount p.h] at hd'
  rw [show val y [p.r,p.dr] = D * b.real.r (p.real.x y) by
    apply mul_right_cancel₀ D_ne
    simp only [val,mul_zero,add_zero,real,Trial.x,Params.r,Box.real]
    linear_combination hr' + y * hd'] at hm
  exact hm

private theorem cutoff_ok (ht : cutoff p z = true) (hy : y ∈ Icc (0:ℝ) 1) :
    |(1-p.real.x y^2)^2 * deriv p.real.P y +
      2*p.real.h*(1+p.real.x y^2)*p.real.P y*(1-p.real.P y)| ≤
        p.real.h * (1-(p.real.side z)^2)^2 * δ := by
  let k := if z then p.l+p.h else p.l
  have hk : (k:ℝ) = D * p.real.side z := by
    dsimp only [k,Trial.side,real]
    cases z <;> simp only [Bool.false_eq_true,ite_false,ite_true,Int.cast_add,cast_amount p.l,
      cast_amount p.h]
    ring
  have xx := (xdata (y := y) p).mul (xdata p)
  have ss := valid_single (b := bits) (x := y) (S*S)
  have pp := data (y := y) p.P
  have v := (((ss.sub xx).mul (ss.sub xx)).mul (slope p.P)).add
    ((((ss.add xx).mul pp).mul ((valid_single S).sub pp)).scale (2*p.h))
  refine rescale 5 hy (show small _ (p.h*(S*S-k*k)*(S*S-k*k)) = true from ht) v ?_ ?_
  · push_cast
    rw [show (S:ℝ) = D by rfl,cast_amount p.h]
    change _ = _ * (_ * deriv (poly p.P) y +
      2 * unit p.h * (1+p.real.x y^2)*poly p.P y*(1-poly p.P y))
    ring
  push_cast
  rw [show (S:ℝ) = D by rfl,hk,cast_amount p.h]
  change _ = _ * (unit p.h * _)
  ring

private theorem lapse_ok (ht : lapse p b = true) (hy : y ∈ Icc (0:ℝ) 1) :
    |deriv p.real.A y + b.real.L * deriv p.real.P y * p.real.A y| ≤ p.real.h*δ := by
  have v := ((slope (y := y) p.A).scale (S*S)).add
    (((slope p.P).mul (data p.A)).scale b.L)
  refine rescale 3 hy (show small _ (p.h*S*S) = true from ht) v ?_ ?_
  · push_cast
    rw [show (S:ℝ) = D by rfl,cast_amount b.L]
    simp only [real,Box.real]
    ring
  push_cast
  rw [show (S:ℝ) = D by rfl,cast_amount p.h]
  simp only [real]
  ring


private theorem metricX_ok (ht : metricX p b = true)
    (hr : p.r*S = b.c*S+b.d*p.l) (hd : p.dr*S = b.d*p.h) (hy : y ∈ Icc (0:ℝ) 1) :
    let r := b.real.r (p.real.x y)
    |r^2 * deriv p.real.X y + 5*b.real.d*p.real.h*r*p.real.X y +
      p.real.h*p.real.A y*p.real.Y y| ≤ p.real.h*δ := by
  have r := rdata (y := y) hr hd
  have v := ((((r.mul r).mul (slope p.X)).scale S).add
    ((r.mul (data p.X)).scale (5*b.d*p.h))).add
    (((data p.A).mul (data p.Y)).scale (S*p.h))
  refine rescale 4 hy (show small _ (p.h*S*S*S) = true from ht) v ?_ ?_
  · push_cast
    rw [show (S:ℝ) = D by rfl,cast_amount b.d,cast_amount p.h]
    simp only [real,Box.real]
    ring
  push_cast
  rw [show (S:ℝ) = D by rfl,cast_amount p.h]
  simp only [real]
  ring

private theorem metricY_ok (ht : metricY p b = true)
    (hr : p.r*S = b.c*S+b.d*p.l) (hd : p.dr*S = b.d*p.h) (hy : y ∈ Icc (0:ℝ) 1) :
    let r := b.real.r (p.real.x y)
    |p.real.A y*r * deriv p.real.Y y - 20*p.real.h*b.real.d^2*r*p.real.X y -
      5*p.real.h*b.real.d*p.real.A y*p.real.Y y +
      2*p.real.h*b.real.d*p.real.A y^2*r^2| ≤ p.real.h*δ := by
  have r := rdata (y := y) hr hd
  have A := data (y := y) p.A
  have v := (((((A.mul r).mul (slope p.Y)).scale (S*S*S)).sub
    ((r.mul (data p.X)).scale (20*p.h*b.d*b.d*S))).sub
    ((A.mul (data p.Y)).scale (5*p.h*b.d*S*S))).add
    ((((A.mul A).mul r).mul r).scale (2*p.h*b.d))
  refine rescale 6 hy (show small _ (p.h*S*S*S*S*S) = true from ht) v ?_ ?_
  · push_cast
    rw [show (S:ℝ) = D by rfl,cast_amount b.d,cast_amount p.h]
    simp only [real,Box.real]
    ring
  push_cast
  rw [show (S:ℝ) = D by rfl,cast_amount p.h]
  simp only [real]
  ring

private theorem optical_ok (ht : optical p = true)
    (hr : p.r*S = b.c*S+b.d*p.l) (hd : p.dr*S = b.d*p.h) (hy : y ∈ Icc (0:ℝ) 1) :
    |p.real.T y*p.real.X y - p.real.A y*b.real.r (p.real.x y)| ≤ δ := by
  have v := ((data p.T).mul (data p.X)).sub ((data p.A).mul (rdata (y := y) hr hd))
  rw [← one_mul δ]
  refine rescale 2 hy (show small _ (S*S) = true from ht) v ?_ ?_
  · simp only [real]; ring
  push_cast
  rw [show (S:ℝ) = D by rfl]
  ring

theorem check_spec (ht : p.check b z = true) : p.real.Local b.real z := by
  simp only [Panel.check,bounds,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh,hr⟩,hd⟩,hi⟩,ha⟩,hx⟩,hy⟩,hw⟩,hc⟩,hl⟩,hm⟩,hn⟩,ho⟩ := ht
  refine ⟨?_,?_,?_,?_,?_,?_,?_,poly_diff _,poly_diff _,poly_diff _,poly_diff _,
    fun _ => cutoff_ok hc,fun _ => lapse_ok hl,fun _ => metricX_ok hm hr hd,
    fun _ => metricY_ok hn hr hd,fun _ => optical_ok ho hr hd⟩
  · simpa only [real,unit_zero] using unit_strict hh
  · intro hz
    simp only [hz,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hi
    refine ⟨?_,?_,fun y he => ?_⟩
    · simpa only [real,unit_zero] using unit_mono hi.1.1
    · simpa only [real,unit_self,unit_add] using unit_mono hi.1.2
    simpa only [real,unit_neg,unit_self,show unit (3*S/4) = 3/4 by norm_num [unit,D,S]]
      using bound_spec hi.2 he
  · intro hz
    simp only [hz,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hi
    refine ⟨?_,?_,fun y he => ?_⟩
    · simpa only [real,unit_neg,unit_self] using unit_mono hi.1.1
    · simpa only [real,unit_zero,unit_add] using unit_mono hi.1.2
    simpa only [real,show unit (S/4) = 1/4 by norm_num [unit,D,S],
      show unit (2*S) = 2 by norm_num [unit,D,S]] using bound_spec hi.2 he
  · intro y he
    simpa only [real,show unit (S/2) = 1/2 by norm_num [unit,D,S],
      show unit (2*S) = 2 by norm_num [unit,D,S]] using bound_spec ha he
  · intro y he
    simpa only [real,show unit (S/2) = 1/2 by norm_num [unit,D,S],
      show unit (128*S) = 128 by norm_num [unit,D,S]] using bound_spec hx he
  · intro y he
    rw [abs_le]
    simpa only [real,mem_Icc,show unit (-256*S) = -256 by norm_num [unit,D,S],
      show unit (256*S) = 256 by norm_num [unit,D,S]] using bound_spec hy he
  · intro y he
    rw [abs_le]
    simpa only [real,mem_Icc,show unit (-8*S) = -8 by norm_num [unit,D,S],
      show unit (8*S) = 8 by norm_num [unit,D,S]] using bound_spec hw he

end Panel
end HawkingRadiation.ProfileCert
