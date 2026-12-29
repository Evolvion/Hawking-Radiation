import HawkingRadiation.DensityCoreFloor

/-! # Cancellation of the initial shifts from fixed-interval rates -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e f : Exterior} {t x a b d : ℝ}

theorem length_lower (hx : x ∈ Ioc (1:ℝ) (101/100))
    (ha : a ≤ e.A x) (hb : b ≤ e.g x) (ha' : 0 < a) (hb' : 0 < b) :
    a*b/2 ≤ L e x - e.τ := by
  have ht := e.temperature
  have hu := e.lapse_le_one hx.1.le
  have hv := (e.speed_bounds hx.1).2.1.trans (e.f_lt_one hx.1.le).le
  have hw : x^2 ≤ 4 := by nlinarith [hx.1,hx.2]
  have hi := e.potential_nonneg hx.1.le
  have hd : e.Dcore x ≤ 4 := by
    have hh := (mul_le_of_le_one_left (e.g_nonneg hx.1.le) hu).trans hv
    exact (mul_le_mul hw hh hi (by norm_num)).trans (by norm_num)
  have hl : L e x + e.τ ≤ 6 := by
    have hh : L e x ≤ 5 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [L_sq e hx.1]
      nlinarith [ht.1,ht.2]
    linarith [ht.2]
  have hm : a*b ≤ e.Dcore x :=
    (mul_le_mul ha hb hb'.le (e.A_pos hx.1.le).le).trans
      (le_mul_of_one_le_left hi (one_le_pow₀ hx.1.le))
  have hg := sub_pos.mpr (tau_lt_L e hx.1)
  linarith only [hm,L_sq e hx.1,mul_le_mul_of_nonneg_right hl hg.le,mul_pos ha' hb']

private theorem shift_cost (hx : 1 < x) (he : e.τ = 4*π*t) (hf : f.τ = 4*π*t)
    (hb : 0 < b) (h₁ : b ≤ L e x - e.τ) (h₂ : b ≤ L f x - f.τ)
    (hd : f.Dcore x - e.Dcore x ≤ d) (hd' : 0 ≤ d) :
    (y e x - y f x)/t ≤ 8*d/b^3 := by
  have hL := L_pos e hx
  have hL' := L_pos f hx
  have ht := e.temperature.1
  have hτ := hf.trans he.symm
  have hu := L_sq e hx
  have hv := L_sq f hx
  rw [hτ] at h₂ hv
  have hp := hb.trans_le h₁
  have hq := hb.trans_le h₂
  let z := (L e x+e.τ)/(L e x-e.τ) / ((L f x+e.τ)/(L f x-e.τ))
  have hz : 0 < z := by unfold z; positivity
  have hy : (y e x - y f x)/t = log z / e.τ := by
    unfold y z
    rw [hτ,← sub_div,div_div,← he,log_div (x := (L e x+e.τ)/(L e x-e.τ))
      (y := (L f x+e.τ)/(L f x-e.τ)) (by positivity) (by positivity)]
  have hg : z - 1 = 2*e.τ*(L f x-L e x)/((L e x-e.τ)*(L f x+e.τ)) := by
    unfold z
    field_simp
    ring
  rw [hy]
  refine (div_le_div_of_nonneg_right (log_le_sub_one_of_pos hz) ht.le).trans ?_
  rw [hg,div_div]
  have hi : L f x - L e x ≤ 4*d/b := by
    rw [le_div_iff₀ hb]
    rcases le_total (L f x) (L e x) with h|h
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb.le).trans (by positivity)
    linarith only [hu,hv,hd,mul_le_mul_of_nonneg_left (show b ≤ L f x + L e x by linarith)
      (sub_nonneg.mpr h)]
  have hj : b^2 * e.τ ≤ (L e x-e.τ)*(L f x+e.τ)*e.τ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ (by linarith) hb.le hp.le) ht.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity))
    (by positivity)).trans ?_
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hj).trans_eq (by field_simp; ring)

private theorem D_cost
    (hd : |e.g (101/100)-f.g (101/100)| ≤ d) :
    f.Dcore (101/100) - e.Dcore (101/100) ≤ 4*(d + |alpha f/alpha e - 1|) := by
  have hx : (1:ℝ) < 101/100 := by norm_num
  have ha := alpha_pos e
  have hg := (e.speed_bounds hx).2.1.trans (e.f_lt_one hx.le).le
  have hm : 0 ≤ d := (abs_nonneg _).trans hd
  have hh : alpha f - alpha e ≤ |alpha f/alpha e - 1| := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self (alpha f/alpha e - 1)) ha.le
    rw [sub_mul,div_mul_cancel₀ _ ha.ne',one_mul] at h
    exact h.trans (mul_le_of_le_one_right (abs_nonneg _) (e.lapse_le_one hx.le))
  have hu := mul_le_mul_of_nonneg_right (show f.g (101/100)-e.g (101/100) ≤ d by
    linarith only [(abs_le.mp hd).1]) (alpha_pos f).le
  have hv := mul_le_mul_of_nonneg_right hh (e.g_nonneg hx.le)
  have hw := mul_le_of_le_one_right (abs_nonneg (alpha f/alpha e-1)) hg
  have hi : d*alpha f ≤ d := mul_le_of_le_one_right hm (f.lapse_le_one hx.le)
  unfold Exterior.Dcore Exterior.potential
  change (101/100:ℝ)^2*(alpha f*f.g (101/100)) - (101/100:ℝ)^2*(alpha e*e.g (101/100)) ≤ _
  linarith only [hu,hv,hw,hi,hm,abs_nonneg (alpha f/alpha e-1)]

private def anchorBound (a b ρ d z : ℝ) :=
  8 * (4*(d+z))/b^3 + (ρ/a^2)*d

variable {ρ π₀ : ℝ}

private theorem estimate (he : e.τ = 4*π*t) (hf : f.τ = 4*π*t) (hρ : 60 ≤ ρ)
    (ha : 0 < a) (hb : 0 < b) (h₁ : Floor ρ a e) (h₂ : Floor ρ a f)
    (h₃ : b ≤ L e (101/100) - e.τ) (h₄ : b ≤ L f (101/100) - f.τ)
    (hd : ∀ z ∈ Icc (101/100) ρ, |e.g z-f.g z| ≤ d) :
    startError e f t (startTime ρ π₀ t e) (startTime ρ π₀ t f) ≤
      anchorBound a b ρ d |alpha f/alpha e - 1| := by
  have ht := pos_of_mul_pos_right (he ▸ e.temperature.1 : 0 < 4*π*t) (by positivity)
  have hr : 0 < ρ := by linarith
  have hx : (101/100:ℝ) ∈ Icc (101/100) ρ := ⟨le_rfl,by linarith⟩
  have hw := (abs_nonneg _).trans (hd _ hx)
  have hu := shift_cost (by norm_num) he hf hb h₃ h₄ (D_cost (hd _ hx)) (by positivity)
  have hv := (abs_le.mp (harmonic_diff π₀ ha h₁ h₂ hd hx)).1
  unfold startError startTime anchorBound
  apply max_le _ (by positivity)
  rw [show (y e (101/100) - t*harmonic ρ π₀ e (101/100) -
      (y f (101/100) - t*harmonic ρ π₀ f (101/100)))/t =
    (y e (101/100) - y f (101/100))/t -
    (harmonic ρ π₀ e (101/100)-harmonic ρ π₀ f (101/100)) by field_simp; ring]
  linarith only [hu,hv]

def startSeq (ρ π₀ : ℝ) (e : ℕ → Exterior) (t : ℕ → ℝ) (n : ℕ) :=
  startTime ρ π₀ (t n) (e n)

theorem start_ge (e : Exterior) (ht : 0 < t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀) :
    t ≤ startTime ρ π₀ t e := le_mul_of_one_le_right ht.le (harmonic_start e hρ hπ)

variable {e f : ℕ → Exterior} {t : ℕ → ℝ}

def refs (e : ℕ → Exterior) (n : ℕ) := reference (e n).τ

theorem Fixed.matching (h : Fixed e t ρ) (hl : CoreLimit e t)
    (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, startSeq ρ π₀ e t n ≤ 1 ∧ startSeq ρ π₀ (refs e) t n ≤ 1) :
    Matching e (refs e) t (startSeq ρ π₀ e t) (startSeq ρ π₀ (refs e) t) := by
  have hh := h.floors hl hρ
  obtain ⟨d,hd,h₀⟩ := h
  let a := floorValue/2
  let A := AStar/2
  let b := A*a/2
  have ha : 0 < a := half_pos floorValue_pos
  have hA : 0 < A := half_pos AStar_pos
  have hb : 0 < b := half_pos (mul_pos hA ha)
  have hx : (101/100:ℝ) ∈ Ioc (1:ℝ) (101/100) := by constructor <;> norm_num
  have hy : (101/100:ℝ) ∈ Icc (101/100) ρ := ⟨le_rfl,by linarith⟩
  have ht := cold_scale hl.cold hl.scale
  have hw := (((hd.add hr).const_mul 4).const_mul 8).div_const (b^3)
  have hz := hw.add (hd.const_mul (ρ/a^2))
  rw [add_zero,mul_zero,mul_zero,zero_div,mul_zero,add_zero] at hz
  have hi : ∀ᶠ n in atTop,
      startError (e n) (refs e n) (t n) (startSeq ρ π₀ e t n) (startSeq ρ π₀ (refs e) t n) ≤
      anchorBound a b ρ (d n) |ratio (e n)-1| := by
    filter_upwards [hh,h₀,ht.eventually reference_temperature,
      hl.fixed.eventually_const_lt (half_lt_self AStar_pos),
      (alpha_reference.comp ht).eventually_const_lt (half_lt_self AStar_pos)]
      with n hn hdn hτ he hf
    exact estimate (hl.scale n) (hτ.trans (hl.scale n)) hρ ha hb hn.1 hn.2
      (length_lower hx he.le (hn.1 _ hy) hA ha)
      (length_lower hx hf.le (hn.2 _ hy) hA ha) hdn
  unfold Matching
  apply tendsto_const_nhds.squeeze' hz
  · filter_upwards [hu] with n hn
    have hu' : 0 < startSeq ρ π₀ e t n := (scale_pos hl.scale n).trans_le (start_ge (e n) (scale_pos hl.scale n) hρ hπ)
    have hg := log_nonpos (hu'.le.trans (le_max_left _ _)) (max_le hn.1 hn.2)
    exact mul_nonneg (le_max_right _ _) (by linarith)
  filter_upwards [hu,hi] with n hn hin
  have htn := scale_pos hl.scale n
  have hg : t n ≤ max (startSeq ρ π₀ e t n) (startSeq ρ π₀ (refs e) t n) :=
    (start_ge (e n) htn hρ hπ).trans (le_max_left _ _)
  have hw' := log_nonpos (htn.le.trans hg) (max_le hn.1 hn.2)
  have hc : 1 - log (max (startSeq ρ π₀ e t n) (startSeq ρ π₀ (refs e) t n)) ≤
      scaleLog (t n) := by
    rw [scaleLog,one_div,log_inv]
    linarith only [log_le_log htn hg]
  have hp := (show 0 ≤ startError _ _ _ _ _ from le_max_right _ _).trans hin
  apply (mul_le_mul hin hc (by linarith only [hw']) hp).trans_eq
  unfold anchorBound
  ring

end HawkingRadiation.Density
