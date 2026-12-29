import HawkingRadiation.ProfileCertPlan

/-! # Enclosures of the original geometric fields

Recover H and B from the two regular trial variables. Only the trial
lapse appears in the reconstructed expressions and it is at least 1/2.
The error estimate is uniform over the closed layer. -/

open Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

def Point.trialH (v : Point) (u : Params) : ℝ := u.d * v.X / v.A^2

def Point.trialB (v : Point) (u : Params) : ℝ :=
  v.Y / v.A + u.r v.x ^ 2 + 5 * u.r v.x * v.trialH u

structure Point.Encloses (v : Point) (u : Params) (e : Data) : Prop where
  lapse : |v.A-e.A (u.r v.x)| ≤ ε
  H : |v.trialH u-e.H e.profile (u.r v.x)| ≤ ε
  B : |v.trialB u-e.profile (u.r v.x)| ≤ ε

variable {u : Params} {e : Data} {v : Point} {y : ℝ} {a : Plan} {q : Panel} {b : Box}

private theorem estimate_H (s : Setup u e) (ha : v.A ∈ Icc (1/2:ℝ) 2)
    (hx : v.X ∈ Icc (1/2:ℝ) 128) (hl : v.GoodA u e) (hg : v.GoodG u e) :
    |v.trialH u-e.H e.profile (u.r v.x)| ≤ 1/10^32 := by
  let r := u.r v.x
  have hp := e.A_pos r
  have h₀ : 0 < v.A := (by norm_num : (0:ℝ) < 1/2).trans_le ha.1
  have hd := s.d.1
  have hv : |v.trialH u| ≤ 32 := by
    have hh : (1/2:ℝ)^2 ≤ v.A^2 := pow_le_pow_left₀ (by norm_num) ha.1 _
    have hxp := (by norm_num : (0:ℝ) < 1/2).trans_le hx.1
    rw [Point.trialH,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith only [hh,mul_le_mul s.d.2 hx.2 hxp.le (by norm_num)]
  have he : e.A r ^ 2 * (v.trialH u-e.H e.profile r) =
      u.d*(v.X-fieldX u e v.x) - (v.A-e.A r)*(v.A+e.A r)*v.trialH u := by
    simp only [Point.trialH,fieldX,r]
    field_simp
    ring
  have h₁ : |u.d*(v.X-fieldX u e v.x)| ≤ 1/20*(2000*budget) := by
    rw [abs_mul,abs_of_pos hd]
    exact mul_le_mul s.d.2 hg.1 (abs_nonneg _) (by norm_num)
  have h₂ : |(v.A-e.A r)*(v.A+e.A r)*v.trialH u| ≤ 16*δ*3*32 := by
    rw [abs_mul,abs_mul,abs_of_pos (add_pos h₀ hp)]
    exact mul_le_mul (mul_le_mul hl (by linarith only [ha.2,(e.A_range r).2])
      (add_pos h₀ hp).le (by have := δ_pos; positivity)) hv (abs_nonneg _)
      (by have := δ_pos; positivity)
  have hh := (abs_sub ..).trans (add_le_add h₁ h₂)
  rw [← he,abs_mul,abs_of_pos (sq_pos_of_pos hp)] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  refine hh.trans ?_
  rw [budget,δ_eq]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) (s.Amin r) 2]

private theorem estimate_B (s : Setup u e) (ha : v.A ∈ Icc (1/2:ℝ) 2)
    (hy : |v.Y| ≤ 256) (hr : u.r v.x ∈ Icc (1:ℝ) 7)
    (hl : v.GoodA u e) (hg : v.GoodG u e)
    (hh : |v.trialH u-e.H e.profile (u.r v.x)| ≤ 1/10^32) :
    |v.trialB u-e.profile (u.r v.x)| ≤ ε := by
  let r := u.r v.x
  have hp := e.A_pos r
  have hr' := zero_lt_one.trans_le hr.1
  have h₀ : 0 < v.A := (by norm_num : (0:ℝ) < 1/2).trans_le ha.1
  have he : e.A r * (v.trialB u-e.profile r) =
      (v.Y-fieldY u e v.x) - (v.A-e.A r)*(v.Y/v.A) +
        e.A r*(5*r)*(v.trialH u-e.H e.profile r) := by
    simp only [Point.trialB,fieldY,r]
    field_simp
    ring
  have h₁ : |(v.A-e.A r)*(v.Y/v.A)| ≤ 16*δ*512 := by
    rw [abs_mul,abs_div,abs_of_pos h₀]
    exact mul_le_mul hl ((div_le_iff₀ h₀).mpr (by linarith only [ha.1,hy]))
      (div_nonneg (abs_nonneg _) h₀.le) (by have := δ_pos; positivity)
  have h₂ : |e.A r*(5*r)*(v.trialH u-e.H e.profile r)| ≤ 35*(1/10^32) := by
    rw [abs_mul,abs_of_pos (mul_pos hp (mul_pos (by norm_num) hr'))]
    have hm : e.A r*(5*r) ≤ 35 :=
      (mul_le_mul (e.A_range r).2 (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 5))
        (mul_pos (by norm_num) hr').le zero_le_one).trans (by norm_num)
    exact mul_le_mul hm hh (abs_nonneg _) (by norm_num)
  have hv := (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add hg.2 h₁)) h₂)
  rw [← he,abs_mul,abs_of_pos hp] at hv
  apply le_of_mul_le_mul_left _ hp
  refine hv.trans ?_
  rw [budget,δ_eq,ε]
  linarith only [s.Amin r]

theorem Panel.Ready.encloses (h : Ready b e q) (s : Setup b.real e) (hy : y ∈ Icc (0:ℝ) 1) :
    (q.real.atPoint y).Encloses b.real e := by
  obtain ⟨_,hc⟩ := h.toChecked.local_spec
  have hl := h.goodA y hy
  have hg := h.goodG y hy
  have hh := estimate_H s (hc.lapse y hy) (hc.X y hy) hl hg
  exact ⟨le_trans hl (by norm_num [δ_eq,ε]),hh.trans (by norm_num [ε]),
    estimate_B s (hc.lapse y hy) (hc.Y y hy) (s.range (hc.xmem hy)) hl hg hh⟩

theorem Plan.Certified.fields (h : a.Certified e) {r : ℝ} (hr : r ∈ Icc e.lo e.R) :
    ∃ p ∈ a.panels, ∃ y ∈ Icc (0:ℝ) 1, a.b.real.r (p.real.x y) = r ∧
      (p.real.atPoint y).Encloses a.b.real e ∧ |p.real.T y - a.b.real.d/e.model.g r| ≤ ε := by
  obtain ⟨p,hp,y,hy,he,ht⟩ := h.cover hr
  exact ⟨p,hp,y,hy,he,(h.ready _ hp).encloses h.setup hy,ht⟩

end HawkingRadiation.ProfileCert
