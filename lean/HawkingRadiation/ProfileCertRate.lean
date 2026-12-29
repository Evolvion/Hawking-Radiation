import HawkingRadiation.ProfileCertFit

/-! # Accuracy of the wave equation in the certified layer

The shape polynomial 1+ey is bounded below by 1. Its rounding, the
rounding of the two numerators, and the error on d/g are all included
in the following estimates for the physical rates.
-/

open Set
noncomputable section
namespace HawkingRadiation.ProfileCert.Panel
open FiniteLayer

variable {q : Panel} {cfg : Box} {e : Data} {x y : ℝ} {a b prev next : ℤ}

private theorem Shape.row_err (s : q.Shape) (a b prev next : ℤ) (hx : |x| ≤ 1) :
    |((q.row a b prev next).1:ℝ) + x*(q.row a b prev next).2 -
      (Pack.unit:ℝ)*unit q.h*freq a b x*(unit next + q.ratio*unit prev)| ≤ 2 := by
  let c := (Pack.unit:ℝ)*unit q.h*(unit next + q.ratio*unit prev)
  have he : |(q.coeff prev next (a+b):ℝ) - c*(((a+b:ℤ):ℝ)/2^65)| ≤ 1 :=
    s.coeff_err _ _ _
  have hf : |(q.coeff prev next (b-a):ℝ) - c*(((b-a:ℤ):ℝ)/2^65)| ≤ 1 :=
    s.coeff_err _ _ _
  rw [show ((q.row a b prev next).1:ℝ) + x*(q.row a b prev next).2 -
      (Pack.unit:ℝ)*unit q.h*freq a b x*(unit next + q.ratio*unit prev) =
      ((q.coeff prev next (a+b):ℝ) - c*(((a+b:ℤ):ℝ)/2^65)) +
        x*((q.coeff prev next (b-a):ℝ) - c*(((b-a:ℤ):ℝ)/2^65)) by
      simp only [c,row,freq,Int.cast_add,Int.cast_sub]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add he (mul_le_mul hx hf (abs_nonneg _) zero_le_one)).trans (by norm_num)

private theorem Shape.turn_err_aux (s : q.Shape) (a b prev : ℤ) (v : List ℤ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |Pack.rateEval x y (q.turn a b prev v) -
      (Pack.unit:ℝ)*unit q.h*freq a b x*
        ((1+q.ratio*y)*Series.poly v y + q.ratio*unit prev)| ≤ 2*((v.length:ℝ)+1) := by
  induction v generalizing prev with
  | nil =>
    simpa only [turn,row,Pack.rateEval,List.length_nil,Nat.cast_zero,Series.poly,
      Series.val,unit_zero,zero_div,mul_zero,zero_add,add_zero,mul_one] using
      s.row_err a b prev 0 hx
  | cons c v ih =>
    let u := (Pack.unit:ℝ)*unit q.h*freq a b x
    have hc : Series.poly (c::v) y = unit c + y * Series.poly v y := by
      simp only [Series.poly,Series.val,unit,add_div,mul_div_assoc]
    rw [turn,show Pack.rateEval x y (q.row a b prev c :: q.turn a b c v) -
        (Pack.unit:ℝ)*unit q.h*freq a b x*
          ((1+q.ratio*y)*Series.poly (c::v) y + q.ratio*unit prev) =
        (((q.row a b prev c).1:ℝ)+x*(q.row a b prev c).2 - u*(unit c + q.ratio*unit prev)) +
          y*(Pack.rateEval x y (q.turn a b c v) -
             u*((1+q.ratio*y)*Series.poly v y + q.ratio*unit c)) by
          simp only [u,row,Pack.rateEval,hc]; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    refine (add_le_add (s.row_err a b prev c hx)
      (mul_le_mul hy (ih c) (abs_nonneg _) zero_le_one)).trans ?_
    rw [List.length_cons]
    push_cast
    linarith

private theorem Shape.lead_err_eval (s : q.Shape) (x : ℝ) (hy : |y| ≤ 1) :
    |Pack.rateEval x y q.lead - (Pack.unit:ℝ)*(1+q.ratio*y)| ≤ 1 := by
  rw [show Pack.rateEval x y q.lead - (Pack.unit:ℝ)*(1+q.ratio*y) =
      y*((((Pack.unit:ℤ)*q.dr/q.r:ℤ):ℝ) - (Pack.unit:ℝ)*q.ratio) by
        simp only [Pack.rateEval,lead,Int.cast_natCast,Int.cast_zero]; ring,abs_mul]
  exact (mul_le_mul hy s.lead_err (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem Shape.damp_err_eval (s : q.Shape) (x y : ℝ) :
    |Pack.rateEval x y q.damp - (Pack.unit:ℝ)*(2*q.ratio)| ≤ 1 := by
  simp only [Pack.rateEval,damp,Int.cast_zero,mul_zero,add_zero]
  rw [show (Pack.unit:ℝ)*(2*q.ratio) = 2*(Pack.unit:ℝ)*q.ratio by ring]
  exact s.damp_err

private theorem Shape.turn_err_eval (s : q.Shape) (a b : ℤ) (h : Checked cfg q)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |Pack.rateEval x y (q.turn a b 0 q.T) -
      (Pack.unit:ℝ)*(1+q.ratio*y)*(unit q.h*freq a b x*q.real.T y)| ≤ 192 := by
  have he := s.turn_err_aux a b 0 q.T hx hy
  rw [unit_zero,mul_zero,add_zero] at he
  rw [show (Pack.unit:ℝ)*(1+q.ratio*y)*(unit q.h*freq a b x*q.real.T y) =
      (Pack.unit:ℝ)*unit q.h*freq a b x*((1+q.ratio*y)*Series.poly q.T y) by
      simp only [real]; ring]
  exact he.trans (by linarith only [show (q.T.length:ℝ) ≤ 95 by exact_mod_cast h.size])

private theorem lower_bound {A z : ℝ}
    (ha : |A-(Pack.unit:ℝ)*z| ≤ 1) (hz : 1 ≤ z) : (Pack.unit:ℝ)/16 ≤ A := by
  have hu := Pack.unit_pos
  linarith only [(abs_le.mp ha).1,mul_le_mul_of_nonneg_left hz hu.le,
    show (2:ℝ) ≤ Pack.unit by norm_num [Pack.unit]]

private theorem rate_err {A B z t : ℝ}
    (ha : |A-(Pack.unit:ℝ)*z| ≤ 1) (hz : 1 ≤ z)
    (hb : |B-(Pack.unit:ℝ)*z*t| ≤ 192) (ht : |t| ≤ 64) :
    |B/A-t| ≤ 1/10^27 := by
  have hl := lower_bound ha hz
  have hp := (div_pos Pack.unit_pos (by norm_num : (0:ℝ) < 16)).trans_le hl
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    show B-A*t = (B-(Pack.unit:ℝ)*z*t) - (A-(Pack.unit:ℝ)*z)*t by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  refine (add_le_add hb (mul_le_mul ha ht (abs_nonneg _) zero_le_one)).trans ?_
  exact le_trans (by norm_num [Pack.unit])
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 1/10^27))

private theorem Shape.one_le (s : q.Shape) (hy : y ∈ Icc (0:ℝ) 1) :
    1 ≤ 1+q.ratio*y := le_add_of_nonneg_right (mul_nonneg s.scale.1.le hy.1)

private theorem Shape.damping (s : q.Shape) (x : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    |Pack.rateEval x y q.damp / Pack.rateEval x y q.lead -
      2*unit q.dr/(unit q.r+unit q.dr*y)| ≤ Pack.rateError := by
  let t := 2*q.ratio/(1+q.ratio*y)
  have hz := s.one_le hy
  have hp := zero_lt_one.trans_le hz
  have ht : |t| ≤ 64 := by
    have hr := s.scale
    rw [show t = 2*q.ratio/(1+q.ratio*y) by rfl,abs_of_nonneg
      (div_nonneg (by linarith only [hr.1]) hp.le),div_le_iff₀ hp]
    linarith only [hz,hr.2]
  have he : (Pack.unit:ℝ)*(1+q.ratio*y)*t = (Pack.unit:ℝ)*(2*q.ratio) := by
    rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
  have he' : 2*unit q.dr/(unit q.r+unit q.dr*y) = t := by
    have hr := zero_lt_one.trans s.radius
    have hd := s.dr.1
    have hp' : 0 < unit q.r + unit q.dr*y :=
      add_pos_of_pos_of_nonneg hr (mul_nonneg hd.le hy.1)
    dsimp only [t]
    rw [div_eq_div_iff hp'.ne' hp.ne']
    unfold ratio
    field_simp
  rw [he']
  exact (rate_err (s.lead_err_eval x (by rw [abs_of_nonneg hy.1]; exact hy.2)) hz
      (by rw [he]; exact (s.damp_err_eval x y).trans (by norm_num)) ht).trans
    (by norm_num [Pack.rateError])

private theorem Ready.turning (h : Ready cfg e q) (s : q.Shape)
    (ha : a ∈ Icc 0 (2^66)) (hb : b ∈ Icc 0 (2^66)) (hx : |x| ≤ 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    |Pack.rateEval x y (q.turn a b 0 q.T) / Pack.rateEval x y q.lead -
      unit q.dr * freq a b x / e.model.g (unit q.r+unit q.dr*y)| ≤ Pack.rateError := by
  have hy' : |y| ≤ 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  obtain ⟨_,hc⟩ := h.toChecked.local_spec
  have hw : |unit q.h*freq a b x| ≤ 8 := by
    rw [abs_mul,abs_of_pos s.width.1]
    exact (mul_le_mul s.width.2 (freq_le ha hb hx) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht : |unit q.h*freq a b x*q.real.T y| ≤ 64 := by
    rw [abs_mul]
    exact (mul_le_mul hw (hc.T y hy) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hn := rate_err (s.lead_err_eval x hy') (s.one_le hy)
    (s.turn_err_eval a b h.toChecked hx hy') ht
  have he : unit q.dr * freq a b x / e.model.g (unit q.r+unit q.dr*y) =
      unit q.h * freq a b x * (cfg.real.d / e.model.g (cfg.real.r (q.real.x y))) := by
    rw [← h.toChecked.coordinates.2.1,h.toChecked.coordinates.1]
    ring
  rw [he]
  refine (abs_sub_le _ (unit q.h*freq a b x*q.real.T y) _).trans ?_
  rw [← mul_sub,abs_mul]
  exact (add_le_add hn (mul_le_mul hw (h.optical y hy) (abs_nonneg _) (by norm_num))).trans
    (by norm_num [ε,Pack.rateError])

/-- Every checked layer panel yields a certified wave operator, uniformly
in its dyadic frequency interval. No additional residual tests are needed. -/
theorem Ready.rate_valid (h : Ready cfg e q) (hs : Setup cfg.real e) (n : ℕ)
    (ha : a ∈ Icc 0 (2^66)) (hb : b ∈ Icc 0 (2^66)) (hx : |x| ≤ 1) :
    (q.rate n a b).Valid n x
      (fun y => unit q.dr * freq a b x / e.model.g (unit q.r + unit q.dr*y))
      (fun y => 2 * unit q.dr / (unit q.r+unit q.dr*y)) 0 := by
  have s := h.toChecked.shape hs
  obtain ⟨A,hA,eA,vA⟩ := Pack.rateCode_rep s.lead_fit n
  obtain ⟨B,hB,eB,vB⟩ := Pack.rateCode_rep (s.turn_fit h.toChecked ha hb) n
  obtain ⟨C,hC,eC,vC⟩ := Pack.rateCode_rep s.damp_fit n
  refine ⟨A,B,C,0,⟨hA,hB,hC,Pack.Grid.zero _ _ _,eA,eB,eC,map_zero _⟩,?_,?_,?_,?_⟩
  · intro y hy
    rw [vA]
    exact lower_bound (s.lead_err_eval x (by rw [abs_of_nonneg hy.1]; exact hy.2)) (s.one_le hy)
  · intro y hy
    rw [vB,vA]
    exact h.turning s ha hb hx hy
  · intro y hy
    rw [vC,vA]
    exact s.damping x hy
  · intro y _
    simp [Pack.rateError]

end HawkingRadiation.ProfileCert.Panel
