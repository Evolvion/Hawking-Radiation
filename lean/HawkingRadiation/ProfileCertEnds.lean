import HawkingRadiation.ProfileCertStability

/-! # Exact matching and numerical accuracy of the charged ends -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

/-- Approximations to the core lapse and charge and to the outer mass
and charge parameters, in the convention f = 1 − μ/r + ν/r². -/
structure Ends where
  a : ℝ
  q : ℝ
  μ : ℝ
  ν : ℝ

def coreX (r d τ a : ℝ) := (r-1)/(r*d)*a*(a*(r-1)+τ)
def coreY (r τ a : ℝ) := a*(1-r^2) - τ - 5*(r-1)*(a*(r-1)+τ)

structure Initial (u : Params) (v : Point) (f : Ends) : Prop where
  coord : v.x = -1
  lo : v.A ∈ Icc (1/2:ℝ) 1
  amp : |v.A-f.a| ≤ δ
  charge : f.q ∈ Icc (0:ℝ) 1
  net : |v.A*(1-f.q)-u.τ| ≤ δ
  X : |v.X-coreX (u.c-u.d) u.d u.τ v.A| ≤ δ
  Y : |v.Y-coreY (u.c-u.d) u.τ v.A| ≤ δ

structure Final (u : Params) (w : Point) (f : Ends) : Prop where
  coord : w.x = 1
  amp : w.A = 1
  cut : w.P = 0
  charge : |w.Y+(u.c+u.d)^2+5*(u.c+u.d)*u.d*w.X - f.ν| ≤ δ
  mass : |(u.c+u.d) + f.ν/(u.c+u.d)-u.d*w.X - f.μ| ≤ δ

def tailMass (e : Data) := e.R + e.profile e.R/e.R - e.H e.profile e.R

structure Ends.Accurate (f : Ends) (e : Data) : Prop where
  a : |e.a-f.a| ≤ ε
  q : |e.q-f.q| ≤ ε
  μ : |tailMass e-f.μ| ≤ ε
  ν : |e.profile e.R-f.ν| ≤ ε

variable {u : Params} {e : Data} {v w : Point} {f : Ends} {r : ℝ}

theorem core_exact (e : Data) (hr : r ∈ Icc 1 e.lo) :
    e.model.g r = e.a*((1-1/r)*(1-e.q/r)) := by
  obtain ⟨hg,ha,_⟩ := e.solves.core hr
  rw [Data.model,Exterior.g,hg,ha]

theorem tail_exact (e : Data) (hr : e.R ≤ r) :
    e.model.g r = 1-tailMass e/r + e.profile e.R/r^2 := by
  obtain ⟨hg,ha,_⟩ := e.solves.tail hr
  rw [Data.model,Exterior.g,hg,ha,one_mul,tailMass]

theorem Setup.left (s : Setup u e) : u.r (-1) = e.lo := by rw [s.lo,Params.r]; ring
theorem Setup.right (s : Setup u e) : u.r 1 = e.R := by rw [s.hi,Params.r]; ring

theorem Setup.initial_values (s : Setup u e) :
    fieldX u e (-1) = coreX e.lo u.d u.τ e.a ∧
    fieldY u e (-1) = coreY e.lo u.τ e.a := by
  obtain ⟨hb,hh⟩ := e.solves.core_formula (right_mem_Icc.mpr e.lo_gt.le)
  have hr := zero_lt_one.trans e.lo_gt
  have ha := e.apos
  have hd := s.d.1
  rw [fieldX,fieldY,s.left,hb,hh,e.left _ le_rfl,s.charge,coreX,coreY]
  constructor <;> field_simp <;> ring

theorem Setup.final_values (s : Setup u e) :
    u.d * fieldX u e 1 = e.H e.profile e.R ∧
    fieldY u e 1 + e.R^2 + 5*e.R*u.d*fieldX u e 1 = e.profile e.R := by
  have hd := s.d.1
  rw [fieldX,fieldY,s.right,e.right _ le_rfl]
  constructor <;> field_simp
  ring

theorem Initial.accurate (s : Setup u e) (h : Initial u v f) (ha : v.GoodA u e) :
    |v.A-e.a| ≤ 16*δ ∧ |e.a-f.a| ≤ ε ∧ |e.q-f.q| ≤ ε := by
  rw [Point.GoodA,h.coord,s.left,e.left _ le_rfl] at ha
  refine ⟨ha,?_,?_⟩
  · rw [show e.a-f.a = (v.A-f.a)-(v.A-e.a) by ring]
    exact (abs_sub ..).trans ((add_le_add h.amp ha).trans (by norm_num [ε,δ_eq]))
  have he : e.a*(e.q-f.q) = v.A*(1-f.q)-u.τ - (v.A-e.a)*(1-f.q) := by
    rw [s.charge]
    have := e.apos
    field_simp
    ring
  have hb : |(v.A-e.a)*(1-f.q)| ≤ 16*δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr h.charge.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self 1 h.charge.1)).trans ha
  have hi := (abs_sub _ _).trans (add_le_add h.net hb)
  rw [← he,abs_mul,abs_of_pos e.apos] at hi
  apply le_of_mul_le_mul_left _ e.apos
  exact hi.trans ((by norm_num [ε,δ_eq] : δ + 16*δ ≤ (9/10)*ε).trans
    (mul_le_mul_of_nonneg_right s.amin (by norm_num [ε])))


theorem Initial.bootstrap (s : Setup u e) (h : Initial u v f) (ha : v.GoodA u e) :
    v.costG u e ≤ 3*budget^2 := by
  obtain ⟨hd,_⟩ := h.accurate s ha
  have hr := e.lo_gt
  have hr' := zero_lt_one.trans hr
  have hr₇ := e.ordered.le.trans s.radius
  have hx : |v.X-fieldX u e (-1)| ≤ budget := by
    have hu : (e.lo-1)/(e.lo*u.d) ≤ 128 := by
      apply (div_le_iff₀ (mul_pos hr' s.d.1)).mpr
      linarith only [s.relative,mul_le_mul_of_nonneg_right hr.le s.d.1.le]
    have hv : |(v.A+e.a)*(e.lo-1)+u.τ| ≤ 20 := by
      have hb := mul_le_mul (add_le_add h.lo.2 e.a_le) (sub_le_sub_right hr₇ 1)
        (sub_nonneg.mpr hr.le) (by norm_num)
      have hp := mul_nonneg (add_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans h.lo.1)
        e.apos.le) (sub_nonneg.mpr hr.le)
      exact abs_le.mpr ⟨by linarith only [hp,s.temp.1],by linarith only [hb,s.temp.2]⟩
    rw [s.initial_values.1,show v.X-coreX e.lo u.d u.τ e.a =
      (v.X-coreX (u.c-u.d) u.d u.τ v.A) +
      (e.lo-1)/(e.lo*u.d)*(v.A-e.a)*((v.A+e.a)*(e.lo-1)+u.τ) by
        rw [← s.lo]; unfold coreX; ring]
    have hd' := s.d.1
    have h₁ := div_nonneg (sub_nonneg.mpr hr.le) (mul_pos hr' hd').le
    refine (abs_add_le ..).trans ((add_le_add h.X ?_).trans
      (by linarith only [δ_pos] : δ + 128*(16*δ)*20 ≤ 1000000*δ))
    rw [abs_mul,abs_mul,abs_of_nonneg h₁]
    exact mul_le_mul (mul_le_mul hu hd (abs_nonneg _) (by norm_num)) hv (abs_nonneg _)
      (by have := δ_pos; positivity)
  have hy : |v.Y-fieldY u e (-1)| ≤ budget := by
    have hv : |1-e.lo^2-5*(e.lo-1)^2| ≤ 256 := by
      have h₁ := pow_le_pow_left₀ hr'.le hr₇ 2
      have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hr.le) (sub_le_sub_right hr₇ 1) 2
      exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [sq_nonneg e.lo,sq_nonneg (e.lo-1)]⟩
    rw [s.initial_values.2,show v.Y-coreY e.lo u.τ e.a =
      (v.Y-coreY (u.c-u.d) u.τ v.A)+(v.A-e.a)*(1-e.lo^2-5*(e.lo-1)^2) by
        rw [← s.lo]; unfold coreY; ring]
    refine (abs_add_le ..).trans ((add_le_add h.Y ?_).trans
      (by linarith only [δ_pos] : δ + 16*δ*256 ≤ 1000000*δ))
    rw [abs_mul]
    exact mul_le_mul hd hv (abs_nonneg _) ((abs_nonneg _).trans hd)
  rw [Point.costG,h.coord,neg_add_cancel,mul_zero,exp_zero,one_mul]
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx' hy'
  linarith only [hx',hy']

theorem Final.accurate (s : Setup u e) (h : Final u w f) (hg : w.GoodG u e) :
    |tailMass e-f.μ| ≤ ε ∧ |e.profile e.R-f.ν| ≤ ε := by
  rw [Point.GoodG,h.coord] at hg
  have hv : |e.H e.profile e.R-u.d*w.X| ≤ 100*budget := by
    rw [← s.final_values.1,← mul_sub,abs_mul,abs_of_pos s.d.1,abs_sub_comm]
    exact (mul_le_mul s.d.2 hg.1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hu : |e.profile e.R-f.ν| ≤ 5501*budget := by
    have hn := h.charge
    rw [← s.hi] at hn
    rw [← s.final_values.2,show fieldY u e 1+e.R^2+5*e.R*u.d*fieldX u e 1-f.ν =
       (w.Y+e.R^2+5*e.R*u.d*w.X-f.ν) -
       ((w.Y-fieldY u e 1)+5*e.R*u.d*(w.X-fieldX u e 1)) by ring]
    have hb : |5*e.R*u.d*(w.X-fieldX u e 1)| ≤ 3500*budget := by
      have hr := e.R_pos
      have hd := s.d.1
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 5*e.R*u.d)]
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left s.radius (by norm_num : (0:ℝ) ≤ 5))
        s.d.2 hd.le (by norm_num)
      exact (mul_le_mul ht hg.1 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    refine (abs_sub ..).trans ((add_le_add hn ((abs_add_le ..).trans
      (add_le_add hg.2 hb))).trans ?_)
    unfold budget
    linarith only [δ_pos]
  constructor
  · have hm := h.mass
    rw [← s.hi] at hm
    have hb : |(e.profile e.R-f.ν)/e.R| ≤ 5501*budget := by
      rw [abs_div,abs_of_pos e.R_pos]
      exact (div_le_self (abs_nonneg _) e.R_gt.le).trans hu
    rw [show tailMass e-f.μ = (e.R+f.ν/e.R-u.d*w.X-f.μ) +
      (e.profile e.R-f.ν)/e.R - (e.H e.profile e.R-u.d*w.X) by unfold tailMass;ring]
    exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add hm hb)) hv).trans
      (by norm_num [ε,budget,δ_eq]))
  exact hu.trans (by norm_num [ε,budget,δ_eq])

end HawkingRadiation.ProfileCert
