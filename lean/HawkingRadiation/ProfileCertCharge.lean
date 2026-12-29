import HawkingRadiation.ProfileCertPlan
import HawkingRadiation.PackCharged

/-! # Relative error bounds at both charged ends

In the core the approximate numerator and the exact one share the
factor r−1 and the same temperature. In the tail a lower bound at R
also controls the denominator for every r ≥ R. -/

open Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

structure ChargeData where
  a : ℚ
  τ : ℚ
  μ : ℚ
  ν : ℚ

namespace ChargeData

def core (d : ChargeData) := Pack.Charge.core d.a d.τ
def tail (d : ChargeData) := Pack.Charge.tail d.μ d.ν

structure Aligned (d : ChargeData) (p : Plan) : Prop where
  a : (d.a:ℝ) = p.ends.a
  τ : (d.τ:ℝ) = p.b.real.τ
  μ : (d.μ:ℝ) = p.ends.μ
  ν : (d.ν:ℝ) = p.ends.ν
  cap : (d.ν:ℝ) ≤ 1
  edge : 1/25000 ≤ p.b.real.c+p.b.real.d-d.μ+d.ν/(p.b.real.c+p.b.real.d)

variable {e : Data} {p : Plan} {d : ChargeData} {r : ℝ}

theorem core_speed (d : ChargeData) (r : ℝ) :
    d.core.speed r = (r-1)*((d.a:ℝ)*(r-1)+d.τ)/r^2 := by
  simp only [core,Pack.Charge.core,Pack.Charge.speed]
  push_cast
  ring

theorem tail_speed (d : ChargeData) (hr : 0 < r) :
    r*d.tail.speed r = r-d.μ+d.ν/r := by
  simp only [tail,Pack.Charge.tail,Pack.Charge.speed]
  push_cast
  field_simp
  ring

theorem Aligned.core_accurate (h : d.Aligned p) (hp : p.Certified e)
    (hr : 1 < r) (hl : r ≤ e.lo) : d.core.Accurate e.model.g r := by
  have ha := hp.setup.amin
  have ha' := e.apos
  have hr' := zero_lt_one.trans hr
  have hy : 0 < r-1 := sub_pos.mpr hr
  have ht := hp.setup.temp.1
  have hx : 0 < e.a*(r-1) + p.b.real.τ := add_pos_of_pos_of_nonneg (mul_pos ha' hy) ht
  have he : e.model.g r = (r-1)*(e.a*(r-1)+p.b.real.τ)/r^2 := by
    rw [core_exact e ⟨hr.le,hl⟩,hp.setup.charge]
    field_simp
    ring
  rw [Pack.Charge.Accurate,core_speed,h.τ,h.a,he,
    show (r-1)*(p.ends.a*(r-1)+p.b.real.τ)/r^2 /
          ((r-1)*(e.a*(r-1)+p.b.real.τ)/r^2) - 1 =
        (p.ends.a-e.a)*(r-1)/(e.a*(r-1)+p.b.real.τ) by field_simp; ring,
    abs_div,abs_of_pos hx,abs_mul,abs_of_pos hy,abs_sub_comm,div_le_iff₀ hx]
  have hw := (mul_le_mul_of_nonneg_right hp.ends.a hy.le)
  refine hw.trans ?_
  rw [ε]
  linarith only [mul_le_mul_of_nonneg_right ha hy.le,ht,hy]

private theorem Aligned.lower (h : d.Aligned p) (hp : p.Certified e) (hr : e.R ≤ r) :
    1/25000 ≤ r-d.μ+d.ν/r := by
  have hs := e.lo_gt.trans e.ordered
  have hs' := zero_lt_one.trans hs
  have hr' := hs'.trans_le hr
  have hl := h.edge
  rw [← hp.setup.hi] at hl
  have hv : 0 ≤ (r-e.R)*(r*e.R-d.ν) := by
    have hu := mul_le_mul (hs.le.trans hr) hs.le zero_le_one hr'.le
    exact mul_nonneg (sub_nonneg.mpr hr) (by linarith only [hu,h.cap])
  refine hl.trans ?_
  field_simp
  linarith only [hv]

theorem Aligned.tail_accurate (h : d.Aligned p) (hp : p.Certified e) (hr : e.R ≤ r) :
    d.tail.Accurate e.model.g r := by
  have hr₁ := (e.lo_gt.trans e.ordered).trans_le hr
  have hr' := zero_lt_one.trans hr₁
  have ht : 1/25000 ≤ r*d.tail.speed r := by
    rw [tail_speed _ hr']
    exact h.lower hp hr
  have he : r*d.tail.speed r - r*e.model.g r =
      (tailMass e-p.ends.μ) - (e.profile e.R-p.ends.ν)/r := by
    rw [tail_speed _ hr',tail_exact e hr,h.μ,h.ν]
    field_simp
    ring
  have hd : |r*d.tail.speed r - r*e.model.g r| ≤ ε+ε := by
    rw [he]
    refine (abs_sub ..).trans (add_le_add hp.ends.μ ?_)
    rw [abs_div,abs_of_pos hr']
    exact (div_le_self (abs_nonneg _) hr₁.le).trans hp.ends.ν
  have hv : 1/30000 ≤ r*e.model.g r := by
    have ha := (abs_le.mp hd).2
    rw [ε] at ha
    linarith only [ht,ha]
  have hg := (by norm_num : (0:ℝ) < 1/30000).trans_le hv
  rw [Pack.Charge.Accurate,← mul_div_mul_left _ _ hr'.ne',div_sub' hg.ne',mul_one,
    abs_div,abs_of_pos hg,div_le_iff₀ hg]
  exact hd.trans (by rw [ε]; linarith only [hv])

end ChargeData
end HawkingRadiation.ProfileCert
