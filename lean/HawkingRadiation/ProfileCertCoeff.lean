import HawkingRadiation.ProfileCertPlan
import HawkingRadiation.PackRate

/-! # Exact coefficients of the wave equation in a layer panel

Working on 0 ≤ y ≤ 1 and -1 ≤ x ≤ 1, use the affine frequency with
endpoints a/2^64 and b/2^64. Put e = dr/r. The three polynomials used
in the wave solver approximate 1+ey, (1+ey) h ω T(y), and 2e, respectively.
They are rounded by integer division at the common scale Pack.unit.
-/

open Set
noncomputable section
namespace HawkingRadiation.ProfileCert.Panel
open FiniteLayer

def freq (a b : ℤ) (x : ℝ) : ℝ := ((a:ℝ)+b + x*((b:ℝ)-a))/2^65

def ratio (q : Panel) := unit q.dr / unit q.r

def lead (q : Panel) : List (ℤ × ℤ) :=
  [(Pack.unit,0),((Pack.unit:ℤ)*q.dr / q.r,0)]

def damp (q : Panel) : List (ℤ × ℤ) :=
  [(2*(Pack.unit:ℤ)*q.dr / q.r,0)]

def coeff (q : Panel) (prev next k : ℤ) : ℤ :=
  ((Pack.unit:ℤ)*q.h*(q.r*next + q.dr*prev)*k) / (q.r*S*S*2^65)

def row (q : Panel) (a b prev next : ℤ) : ℤ × ℤ :=
  (q.coeff prev next (a+b),q.coeff prev next (b-a))

def turn (q : Panel) (a b prev : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => [q.row a b prev 0]
  | c::cs => q.row a b prev c :: q.turn a b c cs

def rate (q : Panel) (n : ℕ) (a b : ℤ) : Pack.Rate :=
  ⟨Pack.rateCode n q.lead,Pack.rateCode n (q.turn a b 0 q.T),Pack.rateCode n q.damp,0⟩

variable {q : Panel} {cfg : Box} {e : Data} {x y : ℝ} {a b prev next k : ℤ}

private theorem cost_le {v : List ℤ} {c : ℤ} (hc : c ∈ v) : c.natAbs ≤ Series.cost v := by
  induction v with
  | nil => simp at hc
  | cons d v ih =>
    rw [Series.cost]
    rcases List.mem_cons.mp hc with rfl|h
    · omega
    exact (ih h).trans (Nat.le_add_left _ _)

private theorem coeff_bound {v : List ℤ} (hv : Series.bound v (-8*S) (8*S) = true) :
    ∀ c ∈ v, |unit c| ≤ 8 := by
  cases v with
  | nil => simp
  | cons d v =>
    simp only [Series.bound,List.headD_cons,List.tail_cons,Bool.and_eq_true] at hv
    intro c hc
    have hc' : c.natAbs ≤ d.natAbs + Series.cost v := cost_le hc
    have hl := of_decide_eq_true hv.1
    have hu := of_decide_eq_true hv.2
    have hc'' : -8*S ≤ c ∧ c ≤ 8*S := by omega
    rw [abs_le]
    simpa only [show unit (-8*S) = -8 by norm_num [unit,D,S],
      show unit (8*S) = 8 by norm_num [unit,D,S]]
      using And.intro (unit_mono hc''.1) (unit_mono hc''.2)

theorem Checked.coordinates (h : Checked cfg q) :
    unit q.dr = cfg.real.d * unit q.h ∧
    (∀ y : ℝ, cfg.real.r (q.real.x y) = unit q.r + unit q.dr*y) ∧
    (∀ c ∈ q.T, |unit c| ≤ 8) := by
  obtain ⟨z,ht⟩ := h.test
  simp only [Panel.check,bounds,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,hr⟩,hd⟩,_⟩,_⟩,_⟩,_⟩,hw⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ht
  have hr' := congrArg (fun a : ℤ => (a:ℝ)) hr
  have hd' := congrArg (fun a : ℤ => (a:ℝ)) hd
  push_cast at hr' hd'
  rw [show (S:ℝ) = D by rfl,cast_amount q.r,cast_amount cfg.c,cast_amount cfg.d,
    cast_amount q.l] at hr'
  rw [show (S:ℝ) = D by rfl,cast_amount q.dr,cast_amount cfg.d,cast_amount q.h] at hd'
  refine ⟨?_,fun y => ?_,coeff_bound hw⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 D_ne)
    simp only [Box.real]
    linear_combination hd'
  apply mul_right_cancel₀ (pow_ne_zero 2 D_ne)
  simp only [Box.real,Params.r,Trial.x,real]
  linear_combination -hr' - y*hd'

structure Shape (q : Panel) : Prop where
  width : unit q.h ∈ Ioc (0:ℝ) 1
  radius : 1 < unit q.r
  dr : unit q.dr ∈ Ioc (0:ℝ) 1

theorem Checked.shape (h : Checked cfg q) (hs : Setup cfg.real e) : q.Shape := by
  obtain ⟨z,hz⟩ := h.local_spec
  obtain ⟨hd,hr,_⟩ := h.coordinates
  have hw : unit q.h ∈ Ioc (0:ℝ) 1 := by
    refine ⟨hz.width,?_⟩
    change q.real.h ≤ 1
    cases z with
    | false => obtain ⟨h₁,h₂,_⟩ := hz.left rfl; linarith
    | true => obtain ⟨h₁,h₂,_⟩ := hz.right rfl; linarith
  refine ⟨hw,?_,?_⟩
  · have hh := e.lo_gt.trans_le (hs.interval (hz.xmem (left_mem_Icc.mpr zero_le_one))).1
    simpa only [hr,mul_zero,add_zero] using hh
  rw [hd]
  exact ⟨mul_pos hs.d.1 hw.1,(mul_le_mul hs.d.2 hw.2 hw.1.le (by norm_num)).trans (by norm_num)⟩

theorem Shape.rpos (s : q.Shape) : 0 < q.r := by
  apply unit_strict.lt_iff_lt.mp
  rw [unit_zero]
  exact zero_lt_one.trans s.radius

theorem Shape.scale (s : q.Shape) : q.ratio ∈ Ioc (0:ℝ) 1 := by
  have hp := zero_lt_one.trans s.radius
  exact ⟨div_pos s.dr.1 hp,div_le_one_of_le₀ (s.dr.2.trans s.radius.le) hp.le⟩

private theorem floor_err (i j : ℤ) (hj : 0 < j) : |((i/j:ℤ):ℝ) - (i:ℝ)/j| ≤ 1 := by
  have h₀ : (0:ℝ) < j := by exact_mod_cast hj
  have hm := Int.emod_add_mul_ediv i j
  have hl : (0:ℝ) ≤ ((i%j:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg i hj.ne'
  have hu : ((i%j:ℤ):ℝ) < j := by exact_mod_cast Int.emod_lt_of_pos i hj
  have he : ((i%j:ℤ):ℝ) + (j:ℝ)*((i/j:ℤ):ℝ) = (i:ℝ) := by exact_mod_cast hm
  rw [abs_sub_comm,div_sub' h₀.ne',abs_div,abs_of_pos h₀,div_le_one h₀]
  rw [← he,add_sub_cancel_right,abs_of_nonneg hl]
  exact hu.le

theorem Shape.lead_err (s : q.Shape) :
    |(((Pack.unit:ℤ)*q.dr/q.r:ℤ):ℝ) - (Pack.unit:ℝ)*q.ratio| ≤ 1 := by
  have h := floor_err ((Pack.unit:ℤ)*q.dr) q.r s.rpos
  rw [Int.cast_mul,Int.cast_natCast,mul_div_assoc] at h
  simpa only [ratio,unit,div_div_div_cancel_right₀ D_ne] using h

theorem Shape.damp_err (s : q.Shape) :
    |((2*(Pack.unit:ℤ)*q.dr/q.r:ℤ):ℝ) - 2*(Pack.unit:ℝ)*q.ratio| ≤ 1 := by
  have h := floor_err (2*(Pack.unit:ℤ)*q.dr) q.r s.rpos
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,mul_div_assoc] at h
  simpa only [ratio,unit,div_div_div_cancel_right₀ D_ne] using h

theorem Shape.coeff_err (s : q.Shape) (prev next k : ℤ) :
    |(q.coeff prev next k:ℝ) -
      (Pack.unit:ℝ)*unit q.h*(unit next + q.ratio*unit prev)*((k:ℝ)/2^65)| ≤ 1 := by
  have hr := s.rpos
  have hS : 0 < S := by norm_num [S]
  have h := floor_err ((Pack.unit:ℤ)*q.h*(q.r*next + q.dr*prev)*k)
    (q.r*S*S*2^65) (by positivity)
  have he : (((Pack.unit:ℤ)*q.h*(q.r*next + q.dr*prev)*k:ℤ):ℝ) / ((q.r*S*S*2^65:ℤ):ℝ) =
      (Pack.unit:ℝ)*unit q.h*(unit next + q.ratio*unit prev)*((k:ℝ)/2^65) := by
    push_cast
    rw [show (S:ℝ) = D by rfl]
    have hr' : (0:ℝ) < q.r := by exact_mod_cast hr
    simp only [ratio,unit,div_div_div_cancel_right₀ D_ne]
    field_simp [D_ne]
    ring
  exact he ▸ h

end HawkingRadiation.ProfileCert.Panel
