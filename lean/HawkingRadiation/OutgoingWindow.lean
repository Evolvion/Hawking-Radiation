import HawkingRadiation.FixedWallGain
import HawkingRadiation.FarUniform
import HawkingRadiation.InnerWeakWall
import HawkingRadiation.StabilityQualitative

/-! # A controlled interval extending past the thermal radius

The visible mass at one thermal radius controls the speed from the fixed
cut to 1/(4√t). For frequencies above 2√t this interval suffices for
a uniform bound on the reflecting spectrum. At smaller frequencies use
the same endpoint together with the diagonal resolvent.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Density Transfer

def reach (t : ℝ) := 1/(4*√t)
def diskC := diskBound (1/2)

structure Window (e : Exterior) (t ρ : ℝ) : Prop where
  cut : 60 ≤ ρ
  positive : 0 < t
  small : t ≤ 1/16
  inside : t*ρ ≤ 1
  top : 6*scaleLog t*(t*ρ) ≤ 1/2
  visible : e.Mg (1/t) ≤ 3

variable {e : Exterior} {t ρ r k : ℝ}

theorem diskC_pos : 0 < diskC := by unfold diskC diskBound; positivity

theorem reach_sq (ht : 0 < t) : (reach t)^2 = 1/(16*t) := by
  rw [reach,div_pow,mul_pow,Real.sq_sqrt ht.le]
  norm_num

theorem reach_at_top : Tendsto reach (𝓝[>] (0:ℝ)) atTop := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ht.sqrt.const_mul 4
  rw [sqrt_zero,mul_zero] at hu
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    exact show 0 < 4*√x by positivity⟩) |>.congr' (by filter_upwards with x; simp [reach,one_div])

namespace Window
variable (h : Window e t ρ)
include h

theorem pos : 0 < ρ := by linarith [h.cut]
theorem large : 1 < ρ := by linarith [h.cut]
theorem above : t < t*ρ := lt_mul_of_one_lt_right h.positive h.large
theorem time : t < 1 := by linarith [h.small]
theorem wall_inside : ρ ≤ 1/t := (le_div_iff₀ h.positive).mpr (by linarith [h.inside])
theorem mass : e.Mg ρ ≤ 3 := (e.optical_mass_mono h.large.le
    (h.large.le.trans h.wall_inside) h.wall_inside).trans h.visible
theorem long : 1 ≤ reach t := by
  have hp := h.positive
  have hh : √t ≤ 1/4 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [h.small]⟩
  rw [reach,one_le_div (by positivity)]
  linarith
theorem mass_top : Far.mass e t 1 ≤ 3*t := by
  rw [Far.mass_eq _ h.positive]
  linarith only [mul_le_mul_of_nonneg_left h.visible h.positive.le]

theorem floor (hr : r ∈ Icc (t*ρ) (reach t)) : 1/2 ≤ thermal e t r := by
  have ht := h.positive
  have hr' := h.above.trans_le hr.1
  have hp := ht.trans hr'
  rcases le_total r 1 with hl|hl
  · have hm := (Far.mass_mono e ht hr' h.time hl).trans h.mass_top
    unfold Far.mass at hm
    apply le_of_mul_le_mul_left _ hp
    linarith only [hm,hr.1,mul_le_mul_of_nonneg_left h.cut ht.le,ht]
  have hq := Far.q_anti e ht h.time hr' hl
  have hz := (Far.δ_bounds e ht h.time).2.2.2.2
  have hw := h.mass_top
  unfold Far.mass at hw
  unfold Far.q at hq
  rw [one_pow,div_one,div_le_iff₀ (sq_pos_of_pos hp)] at hq
  have hh : Far.δ e t r ≤ 6*t*(reach t)^2 :=
    hq.trans (mul_le_mul (by linarith : Far.δ e t 1 ≤ 6*t)
      (pow_le_pow_left₀ hp.le hr.2 2) (sq_nonneg _) (by positivity))
  rw [reach_sq ht,show 6*t*(1/(16*t)) = (3:ℝ)/8 by field_simp; ring] at hh
  have ha := Far.A_bounds e ht hr'
  have hf := Far.f_bounds e ht hr'
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.1.le ha.2 (by decide : (2:ℕ) ≠ 0)) hf.1.le
  unfold Far.δ at hh
  change 1/2 ≤ Far.A e t r*Far.f e t r
  linarith only [hh,h₁]

theorem edge : 2*√t*reach t = 1/2 := by
  have hp := h.positive
  unfold reach
  field_simp
  ring

theorem low_field {w : Wave (thermal e t) k (Ioi t)}
    (hw : Reflecting w (t*ρ)) (hk : 0 < k) (hl : k ≤ 2*√t) :
    5/6 ≤ w.u (reach t) := by
  have hb := h.inside.trans h.long
  have he := (mul_le_mul_of_nonneg_right hl (zero_le_one.trans h.long)).trans_eq h.edge
  exact hw.field_floor (thermal_speed e h.positive) hk h.above (by norm_num : (0:ℝ) < 1/2)
    (fun _ hx => h.floor hx) he (right_mem_Icc.mpr hb)

theorem data :
    Weyl.SpectrumData (thermal e t) t (t*ρ) (actual e t ρ) :=
  actual_data e h.positive h.large

theorem limit_radius (hi : 2*√t ≤ k) (hk : 0 < k) : (1/2:ℝ)/k ≤ reach t :=
  (div_le_iff₀ hk).mpr (by
    linarith only [h.edge,mul_le_mul_of_nonneg_right hi (zero_le_one.trans h.long)])

variable {w : Wave (thermal e t) k (Ioi t)} {P : Solution (thermal e t) k (Ioi t)}

theorem bounded (ho : Outgoing P) (hw : Reflecting w (t*ρ)) (hk : 0 < k)
    (hi : 2*√t ≤ k) : P.N (t*ρ) ≤ diskC := by
  have ha := h.above
  have hg := thermal_speed e h.positive
  have hh : (0:ℝ) < 1/2 := by norm_num
  have hu := h.limit_radius hi hk
  rcases le_total (k*(t*ρ)) (1/2) with hka | hka
  · have h₁ : t*ρ ≤ (1/2:ℝ)/k := (le_div_iff₀ hk).mpr (by linarith)
    exact ho.density_at_cut hw hg hk ha h₁ hh
      (fun r hr => h.floor ⟨hr.1,hr.2.trans hu⟩) (mul_div_cancel₀ _ hk.ne')
  have hp (x : ℝ) (hx : x ∈ Icc (t*ρ) (t*ρ)) : 0 < w.u x := by
    rw [le_antisymm hx.2 hx.1, hw.1]; norm_num
  refine (ho.wall_density hw hg hk ha le_rfl hp).trans ?_
  rw [H, hw.1, mul_one, diskC,diskBound]
  have hv : Transfer.tail (thermal e t) (t*ρ) / k ≤ 3 / (1/2) := by
    refine (div_le_div_of_nonneg_right (hg.tail_bound ha) hk.le).trans ?_
    rw [← div_mul_eq_div_div, mul_comm (t*ρ) k]
    exact div_le_div_of_nonneg_left (by norm_num) hh hka
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hv) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith : 1/2 * (5/6) ≤ k * (t*ρ)) 2)

def tinyC (ρ : ℝ) := 4*ρ + 512*Negligible.lowConstant*ρ^2

theorem tiny (ho : Outgoing P) (hw : Reflecting w (t*ρ)) (hk : 0 < k)
    (hi : k ≤ 2*√t) :
    |(P.M (t*ρ)).re| + |(P.M (t*ρ)).im| ≤ tinyC ρ*(k*t + t^4/k^2) := by
  have hg := thermal_speed e h.positive
  have ha := h.above
  have hb := h.inside.trans h.long
  have hu := (mul_le_mul_of_nonneg_right hi (zero_le_one.trans h.long)).trans_eq h.edge
  have hh : (0:ℝ) < 1/2 := by norm_num
  have he := Negligible.low_disk ho hw hg hk ha hb hh (by norm_num)
    (fun _ hx => h.floor hx) hu
  have ht := h.positive
  have hρ := h.pos
  have h₀ := Negligible.lowConstant_pos
  let L := Negligible.lowConstant*((t*ρ/(reach t)^2)^2/k^2)
  have hL : L = 256*Negligible.lowConstant*ρ^2*(t^4/k^2) := by
    unfold L
    rw [reach_sq ht]
    field_simp
    ring
  have hl : 0 < L := by rw [hL]; positivity
  have hi' : 0 < (P.M (t*ρ)).im := by
    have hn := ho.N_pos ht.le hk ha
    rw [ho.M_im ht.le ha]
    positivity
  rw [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,sub_zero] at he
  have h₁ : (P.M (t*ρ)).im ≤ L := le_of_mul_le_mul_right
    ((le_add_of_nonneg_left (mul_self_nonneg _)).trans he) hi'
  have h₂ : |(P.M (t*ρ)).re-Transfer.θ w (t*ρ) (reach t)| ≤ L := by
    apply abs_le_of_sq_le_sq _ hl.le
    rw [sq,sq]
    exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans
      (he.trans (mul_le_mul_of_nonneg_left h₁ hl.le))
  have hθ := hw.θ_bounds hg hk ha hb hh (fun _ hx => h.floor hx) hu
  have h₃ := abs_sub_le (P.M (t*ρ)).re (Transfer.θ w (t*ρ) (reach t)) 0
  rw [sub_zero,sub_zero,abs_of_nonneg hθ.1] at h₃
  rw [abs_of_pos hi',tinyC]
  linarith only [h₁,h₂,h₃,hL,hθ.2,show 0 ≤ ρ*(t^4/k^2) by positivity,
    show 0 ≤ Negligible.lowConstant*ρ^2*(k*t) by positivity]

end Window
end HawkingRadiation.FixedWall
