import HawkingRadiation.ProfileCertCutoff

/-! # The amplitude is controlled without differentiating a small error

For polynomial approximants V to A and P to χ, estimate V exp(LP)
by integrating its residual backwards from the right endpoint. -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

/-- All four fixed layer parameters satisfy the following elementary bounds. -/
structure Setup (u : Params) (e : Data) : Prop where
  d : u.d ∈ Ioc (0:ℝ) (1/20)
  height : u.L ∈ Icc (0:ℝ) (1/10)
  temp : u.τ ∈ Icc (0:ℝ) 1
  lo : e.lo = u.c-u.d
  hi : e.R = u.c+u.d
  radius : e.R ≤ 7
  relative : e.lo-1 ≤ 128*u.d
  lapse : e.A = lapse u.c u.d u.L
  initial : e.a = exp (-u.L)
  charge : e.q = 1-u.τ/e.a

variable {u : Params} {e : Data} {x y : ℝ} {w : Point} {p : Trial} {z : Bool}

theorem Setup.interval (c : Setup u e) (hx : x ∈ Icc (-1:ℝ) 1) :
    u.r x ∈ Icc e.lo e.R := by
  rw [c.lo,c.hi]
  unfold Params.r
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hx.1 c.d.1.le],
    by linarith only [mul_le_mul_of_nonneg_left hx.2 c.d.1.le]⟩

theorem Setup.range (c : Setup u e) (hx : x ∈ Icc (-1:ℝ) 1) : u.r x ∈ Icc (1:ℝ) 7 :=
  ⟨e.lo_gt.le.trans (c.interval hx).1,(c.interval hx).2.trans c.radius⟩

theorem Setup.amin (c : Setup u e) : 9/10 ≤ e.a := by
  rw [c.initial]
  linarith only [add_one_le_exp (-u.L),c.height.2]

theorem Setup.Amin (c : Setup u e) (r : ℝ) : 9/10 ≤ e.A r :=
  c.amin.trans (e.A_range r).1

theorem Setup.Aeq (c : Setup u e) (x : ℝ) : e.A (u.r x) = exp (-u.L*chi x) := by
  rw [c.lapse,FiniteLayer.lapse,Params.r,add_sub_cancel_left,mul_div_cancel_left₀ _ c.d.1.ne']

private theorem exp_small {x : ℝ} (hx : x ≤ 1/2) : exp x ≤ 2 :=
  (exp_le_exp.mpr hx).trans ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num))

private theorem exp_lip {x y : ℝ} (hx : x ≤ 1/2) (hy : y ≤ 1/2) :
    |exp x - exp y| ≤ 2*|x-y| := by
  have hd : ∀ s ∈ Iic (1/2:ℝ), ‖deriv exp s‖ ≤ 2 :=
    fun s hs => by rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (exp_pos s)]; exact exp_small hs
  simpa only [Real.norm_eq_abs] using (convex_Iic (1/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => Real.differentiableAt_exp (x := s)) hd hy hx

def Point.Amplitude (v : Point) (u : Params) :=
  |v.A * exp (u.L*v.P) - 1| ≤ 2*(1-v.x)*δ

def Point.GoodA (v : Point) (u : Params) (e : Data) :=
  |v.A-e.A (u.r v.x)| ≤ 16*δ

theorem Point.amp_end (hw : w.x = 1) (ha : w.A = 1) (hp : w.P = 0) :
    w.Amplitude u := by simp [Point.Amplitude,hw,ha,hp]

theorem Point.goodA_of_amp (s : Setup u e) (hw : -1 ≤ w.x)
    (hc : w.Goodχ) (ha : w.Amplitude u) (hv : |w.A| ≤ 2) : w.GoodA u e := by
  have he : |u.L*chi w.x-u.L*w.P| ≤ u.L*(16*δ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg s.height.1,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hc s.height.1
  have hq : u.L * chi w.x ≤ 1/10 :=
    (mul_le_of_le_one_right s.height.1 (cutoff_mem w.x).2).trans s.height.2
  have hr : u.L*w.P ≤ 1/2 := by
    have hu := he.trans (mul_le_mul_of_nonneg_right s.height.2
      (show 0 ≤ 16*δ by have := δ_pos; positivity))
    rw [δ_eq] at hu
    linarith only [hq,(abs_le.mp hu).1]
  have hl := exp_lip (show u.L*chi w.x ≤ 1/2 by linarith only [hq]) hr
  have h₁ : |w.A*(exp (u.L*chi w.x)-exp (u.L*w.P))| ≤ 32/5 * δ := by
    rw [abs_mul]
    refine (mul_le_mul hv hl (abs_nonneg _) (by norm_num)).trans ?_
    have h₀ := mul_le_mul_of_nonneg_right s.height.2 (show 0 ≤ 16*δ by have := δ_pos;positivity)
    linarith only [h₀,he]
  have h₂ : |w.A * exp (u.L*w.P)-1| ≤ 4*δ :=
    ha.trans (mul_le_mul_of_nonneg_right (by linarith only [hw]) δ_pos.le)
  have heq : w.A - e.A (u.r w.x) =
      (w.A*(exp (u.L*chi w.x)-exp (u.L*w.P))+(w.A*exp (u.L*w.P)-1)) * e.A (u.r w.x) := by
    rw [s.Aeq,neg_mul,exp_neg]
    have := exp_pos (u.L*chi w.x)
    field_simp
    ring
  unfold Point.GoodA
  rw [heq,abs_mul,abs_of_pos (e.A_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (e.A_range _).2).trans
    ((abs_add_le ..).trans ?_)
  linarith only [h₁,h₂,δ_pos]


namespace Trial

theorem Local.boundP (c : p.Local u z) (hy : y ∈ Icc (0:ℝ) 1) : p.P y ≤ 2 := by
  cases z with
  | false => exact ((c.left rfl).2.2 y hy).2
  | true => exact ((c.right rfl).2.2 y hy).2.trans (by norm_num)

theorem Local.backward (c : p.Local u z) (s : Setup u e)
    (h : (p.atPoint 1).Amplitude u) (hy : y ∈ Icc (0:ℝ) 1) :
    (p.atPoint y).Amplitude u := by
  let F (z : ℝ) := p.A z * exp (u.L*p.P z)
  have hd (z : ℝ) :
      HasDerivAt F ((deriv p.A z + u.L * deriv p.P z * p.A z) * exp (u.L*p.P z)) z := by
    refine ((c.dA z).hasDerivAt.fun_mul (((c.dP z).hasDerivAt.const_mul u.L).exp)).congr_deriv ?_
    ring
  have hb (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : ‖deriv F v‖ ≤ 2*(p.h*δ) := by
    have hu : u.L*p.P v ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (c.boundP hv) s.height.1).trans
        (by linarith only [s.height.2])
    rw [Real.norm_eq_abs,(hd v).deriv,abs_mul,abs_of_pos (exp_pos _),mul_comm 2]
    exact mul_le_mul (c.amp v hv) (exp_small hu) (exp_pos _).le (mul_nonneg c.width.le δ_pos.le)
  have he := (convex_Icc 0 1).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) hb (right_mem_Icc.mpr zero_le_one) hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hy.2)] at he
  change |F 1-1| ≤ 2*(1-p.x 1)*δ at h
  change |F y-1| ≤ 2*(1-p.x y)*δ
  rw [show F y-1 = (F y-F 1)+(F 1-1) by ring]
  refine (abs_add_le ..).trans ((add_le_add he h).trans_eq ?_)
  unfold x
  ring

theorem Local.goodA (c : p.Local u z) (s : Setup u e)
    (hχ : ∀ y ∈ Icc (0:ℝ) 1, (p.atPoint y).Goodχ)
    (h : (p.atPoint 1).Amplitude u) (hy : y ∈ Icc (0:ℝ) 1) :
    (p.atPoint y).GoodA u e :=
  Point.goodA_of_amp s (c.xmem hy).1 (hχ y hy) (c.backward s h hy)
    (by change |p.A y| ≤ 2; rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans
      (c.lapse y hy).1)]; exact (c.lapse y hy).2)

end Trial
end HawkingRadiation.ProfileCert
