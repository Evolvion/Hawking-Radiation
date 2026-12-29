import HawkingRadiation.OutgoingLimit
import HawkingRadiation.ReferenceWaveHarmonic

/-! # Static phase of the limiting exterior -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open HawkingRadiation.Uniform Density Transfer

def offset (ρ : ℝ) := -log (1-muStar/ρ)/muStar
def profile (t r : ℝ) := 1-t*muStar/r
def deviation (e : Exterior) (t ρ : ℝ) := |e.Mg ρ - muStar| + |e.Mg (1/t) - muStar|

variable {e : Exterior} {t ρ r k b : ℝ}

theorem offset_pos (hρ : 60 ≤ ρ) : 0 < offset ρ := by
  have hp : 0 < ρ := by linarith
  have hu := muStar_pos
  exact div_pos (neg_pos.mpr (log_neg (sub_pos.mpr ((div_lt_one hp).mpr
    (by linarith [muStar_lt_two]))) (sub_lt_self 1 (by positivity)))) hu

theorem deviation_nonneg (e : Exterior) (t ρ : ℝ) : 0 ≤ deviation e t ρ :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

namespace Window

variable (h : Window e t ρ)
include h

theorem profile_mem (hr : t*ρ ≤ r) : profile t r ∈ Ico (1/2:ℝ) 1 := by
  have ht := h.positive
  have hp := (ht.trans h.above).trans_le hr
  have hm := muStar_pos
  have hh : t*muStar/r ≤ 1/2 := (div_le_iff₀ hp).mpr (by
    linarith only [hr,mul_le_mul_of_nonneg_left h.cut ht.le,
      mul_lt_mul_of_pos_left muStar_lt_two ht,ht])
  unfold profile
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

theorem speed_deviation (hr : r ∈ Icc (t*ρ) (reach t)) :
    |thermal e t r-profile t r| ≤ deviation e t ρ + r^2 := by
  have ht := h.positive
  have ha := h.above.trans_le hr.1
  have hp := ht.trans ha
  have hm := h.profile_mem hr.1
  have hd := deviation_nonneg e t ρ
  rcases le_total r 1 with hl|hl
  · have h₁ : ρ ≤ r/t := (le_div_iff₀ ht).mpr (by linarith [hr.1])
    have h₂ := div_le_div_of_nonneg_right hl ht.le
    have hu := h.large.le.trans h₁
    have hb := e.optical_mass_mono h.large.le hu h₁
    have hc := e.optical_mass_mono hu (hu.trans h₂) h₂
    have he : |e.Mg (r/t)-muStar| ≤ deviation e t ρ := by
      unfold deviation
      rw [abs_le]
      constructor <;> linarith only [hb,hc,le_abs_self (e.Mg (1/t)-muStar),
        neg_le_abs (e.Mg ρ-muStar),abs_nonneg (e.Mg (1/t)-muStar),abs_nonneg (e.Mg ρ-muStar)]
    have hf := Far.mass_eq e ht (r:=r)
    unfold Far.mass at hf
    rw [show thermal e t r-profile t r = -(t/r)*(e.Mg (r/t)-muStar) by
      unfold profile; field_simp; linarith only [hf],abs_mul,abs_neg,abs_of_pos (div_pos ht hp)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr ha.le)).trans
      (he.trans (le_add_of_nonneg_right (sq_nonneg _)))
  have he := (thermal_speed e ht).le ha
  rw [abs_le]
  constructor <;> nlinarith only [h.floor hr,he,hm.1,hm.2,hl,hd]

theorem travel_int (hb : t*ρ ≤ b) :
    IntervalIntegrable (ReferenceWave.travel (profile t)) volume (t*ρ) b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hb
  intro r hr
  have hp := (h.positive.trans h.above).trans_le hr.1
  have hm := (h.profile_mem hr.1).1
  have hg : ContinuousAt (profile t) r := by unfold profile; fun_prop (disch := positivity)
  have he : 0 < profile t r := by linarith
  exact (continuousAt_const.div (hg.mul (continuousAt_id.pow 2)) (by
    exact (mul_pos he (sq_pos_of_pos hp)).ne')).continuousWithinAt

theorem travel (hb : t*ρ ≤ b) :
    |t * (∫ r in t*ρ..b, ReferenceWave.travel (profile t) r) - offset ρ| ≤ 2*t/b := by
  have ht := h.positive
  have hρ := h.pos
  have hm := muStar_pos
  have hp := ht.trans h.above
  have hb' := hp.trans_le hb
  let F (r : ℝ) := log (profile t r)/(t*muStar)
  have hd (x : ℝ) (hx : x ∈ Icc (t*ρ) b) :
      HasDerivAt F (ReferenceWave.travel (profile t) x) x := by
    have hu := hp.trans_le hx.1
    have he := (h.profile_mem hx.1).1
    have hg : 0 < 1-t*muStar/x := lt_of_lt_of_le (by norm_num) he
    apply (((((hasDerivAt_const x (t*muStar)).fun_div (hasDerivAt_id' x) hu.ne').const_sub 1).log
      hg.ne').div_const (t*muStar)).congr_deriv
    unfold ReferenceWave.travel profile
    field_simp
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (f := F) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) (h.travel_int hb)
  have hu : profile t (t*ρ) = 1-muStar/ρ := by rw [profile,mul_div_mul_left _ _ ht.ne']
  have he : t*(F b - F (t*ρ))-offset ρ = log (profile t b)/muStar := by
    unfold F offset
    rw [hu]
    field_simp
    ring
  have hf := h.profile_mem hb
  have hg : 0 < profile t b := by linarith [hf.1]
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hg)
  rw [log_inv] at hi
  have hs : (profile t b)⁻¹ - 1 = (t*muStar/b) / profile t b := by
    field_simp
    unfold profile
    field_simp
    ring
  rw [hh,he,abs_div,abs_of_pos hm,abs_of_neg (log_neg hg hf.2),div_le_iff₀ hm]
  rw [hs] at hi
  exact hi.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hf.1).trans_eq
    (by ring))

end Window
end HawkingRadiation.FixedWall
