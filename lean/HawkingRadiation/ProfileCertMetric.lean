import HawkingRadiation.ProfileCertLapse

/-! # The exact regular system on a lapse layer

The change to X and Y removes all derivatives of the cutoff. The result
is linear even for the saturated tangential pressure profile. -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

def fieldX (u : Params) (e : Data) (x : ℝ) :=
  e.A (u.r x)^2 * e.H e.profile (u.r x) / u.d

def fieldY (u : Params) (e : Data) (x : ℝ) :=
  e.A (u.r x)*(e.profile (u.r x)-(u.r x)^2-5*u.r x*e.H e.profile (u.r x))

def rateX (d r A X Y : ℝ) := -A*Y/r^2 - 5*d*X/r
def rateY (d r A X Y : ℝ) := 20*d^2*X/A - 2*d*A*r + 5*d*Y/r

variable {u : Params} {e : Data} {x y : ℝ} {w : Point} {p : Trial} {z : Bool}

theorem Params.dr (u : Params) (x : ℝ) : HasDerivAt u.r u.d x :=
  (((hasDerivAt_id' x).const_mul u.d).const_add u.c).congr_deriv (mul_one _)

theorem Setup.fieldX_d (s : Setup u e) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fieldX u e)
      (rateX u.d (u.r x) (e.A (u.r x)) (fieldX u e x) (fieldY u e x)) x := by
  have hr := zero_lt_one.trans_le (s.range hx).1
  have ha := e.A_pos (u.r x)
  have hd := s.d.1
  refine (((((e.dA _).comp x (u.dr x)).fun_pow 2).fun_mul
    ((e.solves.layer_dH hr).comp x (u.dr x))).div_const u.d).congr_deriv ?_
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,rateX,fieldX,fieldY]
  field_simp
  ring

theorem Setup.fieldY_d (s : Setup u e) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (fieldY u e)
      (rateY u.d (u.r x) (e.A (u.r x)) (fieldX u e x) (fieldY u e x)) x := by
  have hr := zero_lt_one.trans_le (s.range hx).1
  have ha := e.A_pos (u.r x)
  have hd := s.d.1
  refine (((e.dA _).comp x (u.dr x)).fun_mul
    ((((e.solves.layer_dB hr).comp x (u.dr x)).fun_sub ((u.dr x).fun_pow 2)).fun_sub
      (((u.dr x).const_mul 5).fun_mul ((e.solves.layer_dH hr).comp x (u.dr x))))).congr_deriv ?_
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,rateY,fieldX,fieldY]
  field_simp
  ring

def budget : ℝ := 1000000*δ
theorem budget_pos : 0 < budget := mul_pos (by norm_num) δ_pos

def Point.costG (w : Point) (u : Params) (e : Data) :=
  exp (-6*(w.x+1))*((w.X-fieldX u e w.x)^2 + (w.Y-fieldY u e w.x)^2 + budget^2)

def Point.GoodG (w : Point) (u : Params) (e : Data) :=
  |w.X-fieldX u e w.x| ≤ 2000*budget ∧ |w.Y-fieldY u e w.x| ≤ 2000*budget

theorem Point.goodG_of_cost (hx : w.x ≤ 1) (hc : w.costG u e ≤ 3*budget^2) :
    w.GoodG u e := by
  have he : exp (6*(w.x+1)) ≤ 3^12 := by
    refine (exp_le_exp.mpr (show 6*(w.x+1) ≤ (12:ℕ)*1 by push_cast; linarith)).trans ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  have h := (mul_le_mul_of_nonneg_left hc (exp_pos (6*(w.x+1))).le).trans
    (mul_le_mul_of_nonneg_right he (by positivity))
  rw [Point.costG,←mul_assoc,←exp_add,show 6*(w.x+1) + -6*(w.x+1) = 0 by ring,
    exp_zero,one_mul] at h
  have hb : 0 ≤ 2000*budget := mul_nonneg (by norm_num) budget_pos.le
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) hb).mp
    rw [sq_abs]
    linarith only [h,sq_nonneg budget,sq_nonneg (w.Y-fieldY u e w.x)]
  apply (sq_le_sq₀ (abs_nonneg _) hb).mp
  rw [sq_abs]
  linarith only [h,sq_nonneg budget,sq_nonneg (w.X-fieldX u e w.x)]

private theorem div_contract {x y a : ℝ} (hy : 1 ≤ y) (hx : |x| ≤ a) : |x/y| ≤ a := by
  rw [abs_div,abs_of_nonneg (zero_le_one.trans hy)]
  exact (div_le_self (abs_nonneg _) hy).trans hx

private theorem abs_scale {a b k : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : |b| ≤ k) :
    |a*b| ≤ k := by
  rw [abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hb

theorem rateX_diff {r A V X Y U W : ℝ} (s : Setup u e)
    (hr : 1 ≤ r) (ha : A ∈ Icc (9/10:ℝ) 1)
    (hv : |V-A| ≤ 16*δ) (hw : |W| ≤ 256) :
    |rateX u.d r V U W-rateX u.d r A X Y| ≤ |U-X|+|W-Y|+4096*δ := by
  have hp := zero_lt_one.trans_le hr
  have he : rateX u.d r V U W-rateX u.d r A X Y =
      -(5*u.d*(U-X)/r) - A*(W-Y)/r^2 - (V-A)*W/r^2 := by
    unfold rateX
    ring
  have hb : |5*u.d*(U-X)/r| ≤ |U-X| := div_contract hr
    (abs_scale ⟨by linarith [s.d.1],by linarith [s.d.2]⟩ le_rfl)
  have hc : |A*(W-Y)/r^2| ≤ |W-Y| := div_contract (one_le_pow₀ hr)
    (abs_scale ⟨by linarith [ha.1],ha.2⟩ le_rfl)
  have hd : |(V-A)*W/r^2| ≤ 4096*δ := by
    apply div_contract (one_le_pow₀ hr)
    rw [abs_mul]
    exact (mul_le_mul hv hw (abs_nonneg _) ((abs_nonneg _).trans hv)).trans_eq (by ring)
  rw [he]
  refine (abs_sub ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ?_ hc)) hd)
  rwa [abs_neg]


theorem rateY_diff {r A V X Y U W : ℝ} (s : Setup u e)
    (hr : r ∈ Icc (1:ℝ) 7) (ha : A ∈ Icc (9/10:ℝ) 1) (hV : 1/2 ≤ V)
    (hv : |V-A| ≤ 16*δ) (hu : U ∈ Icc (1/2:ℝ) 128) :
    |rateY u.d r V U W-rateY u.d r A X Y| ≤ |U-X|+|W-Y|+4096*δ := by
  have hp := zero_lt_one.trans_le hr.1
  have ha₀ : 0 < A := by linarith [ha.1]
  have hv₀ : 0 < V := by linarith
  have hD := s.d.1
  have hd : 20*u.d^2 ≤ 1/20 := by
    linarith only [pow_le_pow_left₀ s.d.1.le s.d.2 2]
  have he : rateY u.d r V U W-rateY u.d r A X Y =
      (20*u.d^2/A)*(U-X) + 5*u.d*(W-Y)/r -
      (20*u.d^2*U/(A*V) + 2*u.d*r)*(V-A) := by
    unfold rateY
    field_simp
    ring
  have hb : |5*u.d*(W-Y)/r| ≤ |W-Y| := div_contract hr.1
    (abs_scale ⟨by linarith, by linarith [s.d.2]⟩ le_rfl)
  have hc : |(20*u.d^2/A)*(U-X)| ≤ |U-X| := abs_scale
    ⟨by positivity, (div_le_one ha₀).mpr (by linarith [ha.1])⟩ le_rfl
  have hf : 20*u.d^2*U/(A*V) + 2*u.d*r ≤ 256 := by
    have hm : 20*u.d^2*U/(A*V) ≤ 20 := by
      rw [div_le_iff₀ (mul_pos ha₀ hv₀)]
      have h₁ := mul_le_mul hd hu.2 (by linarith [hu.1]) (by norm_num)
      have h₂ := mul_le_mul ha.1 hV (by norm_num) ha₀.le
      linarith only [h₁,h₂]
    linarith only [hm,mul_le_mul s.d.2 hr.2 hp.le (by norm_num)]
  have he' : |(20*u.d^2*U/(A*V) + 2*u.d*r)*(V-A)| ≤ 4096*δ := by
    have hu₀ : 0 < U := by linarith [hu.1]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 20*u.d^2*U/(A*V)+2*u.d*r)]
    exact (mul_le_mul hf hv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  rw [he]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hc hb)) he')

namespace Trial

theorem Local.rX (c : p.Local u z) (s : Setup u e) (hy : y ∈ Icc (0:ℝ) 1) :
    |deriv p.X y - p.h*rateX u.d (u.r (p.x y)) (p.A y) (p.X y) (p.Y y)| ≤ p.h*δ := by
  have hr := (s.range (c.xmem hy)).1
  have hp := zero_lt_one.trans_le hr
  have he := div_contract (one_le_pow₀ (n := 2) hr) (c.metricX y hy)
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) ?_)) he
  unfold rateX
  field_simp
  ring

theorem Local.rY (c : p.Local u z) (s : Setup u e) (hy : y ∈ Icc (0:ℝ) 1) :
    |deriv p.Y y - p.h*rateY u.d (u.r (p.x y)) (p.A y) (p.X y) (p.Y y)| ≤ 2*p.h*δ := by
  have hr := (s.range (c.xmem hy)).1
  have hp := zero_lt_one.trans_le hr
  have ha : 1/2 ≤ p.A y := (c.lapse y hy).1
  have hv : 0 < p.A y := by linarith
  have hm := c.metricY y hy
  dsimp only at hm
  have hh : 1/2 ≤ p.A y*u.r (p.x y) :=
    (by norm_num : (1:ℝ)/2 ≤ 1/2 * 1).trans (mul_le_mul ha hr zero_le_one hv.le)
  have hb := mul_le_mul_of_nonneg_left hh ((abs_nonneg _).trans hm)
  apply le_of_mul_le_mul_left _ (mul_pos hv hp)
  rw [← abs_of_pos (mul_pos hv hp),←abs_mul,abs_of_pos (mul_pos hv hp)]
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) ?_)) (hm.trans ?_)
  · unfold rateY
    field_simp
    ring
  linarith only [hb]

end Trial
end HawkingRadiation.ProfileCert
