import HawkingRadiation.StabilityScore

/-! # Where the lapse can change

A significant drop in effective charge requires a point close to the
stationary radius. The tilted envelope also bounds the lapse variation
on the entire outer part of the interval, without estimating individual
stress components there.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability
open Support

variable [Calibration]
variable {e f : Exterior} {ρ s a b r w : ℝ}

theorem log_length (c : ℝ) :
    log (Layer.L frameL 0 c) = log frameM + K frameL c + frameL*G frameL c := by
  rw [Layer.L,sub_zero,log_mul (by norm_num) (exp_pos _).ne',log_exp,
    Layer.ci_zero,frameM,log_mass]
  ring

theorem length_cap (hc : w ∈ Icc (0:ℝ) (1/4)) : Layer.L frameL 0 w ≤ 2 := by
  apply (log_le_log_iff (Layer.L_pos _ _ (by norm_num)) (by norm_num)).mp
  rw [log_length,frameM,log_mass]
  linarith only [K_cap hc,mul_le_mul_of_nonneg_left (G_cap hc)
    (show 0 ≤ frameL by linarith [frameL_mem.1])]

omit [Calibration] in
theorem charge_continuous (e : Exterior) : ContinuousOn (chargeAt e) (Icc (101/100:ℝ) 6) := by
  intro r hr
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hi : Icc (101/100:ℝ) 6 ⊆ Ici (1:ℝ) := fun x hx => show 1 ≤ x by linarith [hx.1]
  have hz := e.continuous_Z.mono hi
  have hm := continuousOn_id.mul (continuousOn_const (c := (1:ℝ)) |>.sub (e.cf.mono hi))
  have hl := (hm r hr).add ((hz r hr).div continuousWithinAt_id (by linarith : r ≠ 0))
  exact (hz r hr).div (hl.pow 2) (pow_ne_zero 2 (e.L_pos hr' (e.Z_nonneg _)).ne')

namespace Near
variable (h : Near e ρ s)
include h

theorem short' (hr : r ∈ Icc (101/100:ℝ) 6) : lengthAt e r ≤ 201/100 :=
  h.short ⟨hr.1,by linarith [hr.2,h.cut]⟩ (feasible e _)

theorem score_error (hr : r ∈ Icc (101/100:ℝ) 6) :
    |scoreAt e r-log frameM| ≤ 2*s^4 := by
  have hh : scoreAt e r ≤ log (e.Mg ρ) :=
    h.score_bound frameL_mem ⟨hr.1,by linarith [hr.2,h.cut]⟩ (feasible e _)
  have ho := abs_le.mp h.outer
  rw [abs_le]
  constructor <;> linarith only [ho.1,ho.2,hh,h.gap,at_middle (e := e) hr,h.powers.1,
    (by positivity : 0 ≤ s^4)]

theorem length_error (hr : r ∈ Icc (101/100:ℝ) 6) :
    |lengthAt e r-Layer.L frameL 0 (chargeAt e r)| ≤ 12*s^3 := by
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hpos := h.pos
  have ha := abs_le.mp (h.lapse_coordinate hr)
  have hf := abs_le.mp (h.score_error hr)
  have hs : |log (lengthAt e r)-log (Layer.L frameL 0 (chargeAt e r))| ≤ 4*s^3 := by
    rw [log_length,abs_le]
    have hl := show 0 ≤ frameL by linarith [frameL_mem.1]
    have hh := h.powers.2.1
    have hm := mul_le_mul_of_nonneg_left ha.1 hl
    have hp := mul_le_mul_of_nonneg_left ha.2 hl
    unfold scoreAt Exterior.score at hf
    unfold lengthAt chargeAt at hm hp ⊢
    constructor <;> linarith only [hf.1,hf.2,hh,hm,hp,
      mul_le_mul_of_nonneg_right frameL_mem.2 (by positivity : 0 ≤ s^3)]
  have he := log_error (b := 3) (e.L_pos hr' (e.Z_nonneg r))
    (Layer.L_pos frameL (chargeAt e r) (by norm_num : (0:ℝ) < 2))
    (show lengthAt e r ≤ 3 by linarith [h.short' hr])
    (by linarith [length_cap (charge_mem' e hr')])
  change |lengthAt e r-Layer.L frameL 0 (chargeAt e r)| ≤
    3*|log (lengthAt e r)-log (Layer.L frameL 0 (chargeAt e r))| at he
  linarith only [he,hs]

theorem small_tilt : s^4 ≤ frameL := by
  have ht := h.powers
  linarith only [ht.2.1,ht.2.2.1,ht.2.2.2.2,frameL_mem.1]

theorem far : e.Separated frameL (s^4) 6 ρ := by
  intro r hr w hw _
  have hx : 297/100 ≤ e.x r w :=
    (le_div_iff₀ (e.L_pos (show 1 ≤ r by linarith [hr.1]) hw.1)).mpr
      (by linarith only [hr.1,h.short ⟨by linarith [hr.1],hr.2.le⟩ hw])
  have hg := X_mem frameL_mem (e.c_mem (by linarith [hr.1]) hw)
  have hp := h.powers
  have hu : 5*s^2 ≤ e.x r w - X frameL (e.c r w) := by linarith only [hp.2.2.2.2,hx,hg.2]
  linarith only [pow_le_pow_left₀ (by positivity) hu 2]

theorem far_lapse : -log (e.A 6) ≤ s^4 := by
  have hb : ∀ v ∈ Icc 0 (e.Z ρ), e.tilted frameL (s^4) ρ v ≤ log (e.Mg ρ) := by
    intro v hv
    have hr : 1 ≤ ρ := by linarith [h.cut]
    have hz : (0:ℝ) ∈ Icc 0 (e.Z ρ) := ⟨le_rfl,e.Z_nonneg _⟩
    have hu := (e.score_decreasing frameL_mem h.cut h.mass).antitoneOn hz hv hv.1
    have ha := log_nonpos (e.A_pos hr).le (e.lapse_le_one hr)
    have hm := log_le_log (zero_lt_one.trans_le (e.mass_ge_one hr)) (e.M_le_Mg hr)
    have he : e.score frameL ρ 0 = log (e.M ρ)+frameL*log (e.A ρ) := by
      simp [Exterior.score,Exterior.c,Exterior.L]
    rw [he] at hu
    unfold Exterior.tilted
    linarith only [hu,hm,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.small_tilt) ha]
  have hh : scoreAt e 6 - s^4*log (e.A 6) ≤ log (e.Mg ρ) :=
    e.tilted_compare frameL_mem h.small_tilt (by norm_num) (by linarith [h.cut]) h.far
      (feasible e _) hb
  have hs := h.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s^4)
  linarith only [hh,h.gap,at_middle (e := e) (r := 6) (by constructor <;> norm_num)]

theorem left_charge : 1/4-s ≤ chargeAt e (101/100) := by
  have hc := charge_mem' e (by norm_num : (1:ℝ) ≤ 101/100)
  have hg := G_increase hc (right_mem_Icc.mpr (by norm_num)) hc.2
  have ha := (abs_le.mp (h.lapse_coordinate (r := 101/100) (by constructor <;> norm_num))).1
  have ht := (abs_le.mp h.inner).2
  rw [alpha,log_lapse] at ht
  have hp := h.powers
  linarith only [hg.1,ha,ht,hp.2.1,hp.2.2.1,hp.2.2.2.1,h.pos]

theorem right_charge : chargeAt e 6 ≤ s := by
  have hc := charge_mem' e (by norm_num : (1:ℝ) ≤ 6)
  have hg := (G_bounds frameL_mem hc.1).1
  have ha := (abs_le.mp (h.lapse_coordinate (r := 6) (by constructor <;> norm_num))).2
  have hp := h.powers
  linarith only [hg,ha,h.far_lapse,hp.2.1,hp.2.2.1,hp.2.2.2.1,h.pos]

theorem charge_control (ha : 101/100 ≤ a) (hb : b ≤ 6) (hab : a ≤ b) :
    (chargeAt e a-chargeAt e b)/20 ≤ log (e.A b)-log (e.A a)+4*s^3 ∧
    chargeAt e b ≤ chargeAt e a+s := by
  have ha' : 1 ≤ a := by linarith
  have hb' := ha'.trans hab
  have ha₁ := abs_le.mp (h.lapse_coordinate ⟨ha,hab.trans hb⟩)
  have hb₁ := abs_le.mp (h.lapse_coordinate ⟨ha.trans hab,hb⟩)
  have hu := log_le_log (e.A_pos ha') (e.lapse_mono ha' hb' hab)
  have hp := h.powers
  rcases le_total (chargeAt e a) (chargeAt e b) with hc|hc
  · have hg := G_increase (charge_mem' e ha') (charge_mem' e hb') hc
    constructor <;> linarith only [hg.1,ha₁.2,hb₁.1,ha₁.1,hb₁.2,hu,hc,
      hp.2.2.1,hp.2.2.2.1,h.pos,(pow_pos h.pos 3)]
  have hg := G_increase (charge_mem' e hb') (charge_mem' e ha') hc
  constructor <;> linarith only [hg.1,ha₁.2,hb₁.1,hc,h.pos]

theorem must_approach (ha : 101/100 ≤ a) (hb : b ≤ 6) (hab : a ≤ b)
    (hc : s ≤ chargeAt e a-chargeAt e b) :
    ∃ r ∈ Ico a b, |r-radius (chargeAt e r)| ≤ 20*s^2 := by
  have ht := h.pos
  have hp := h.powers
  by_contra hn
  have hx : e.Separated frameL (s^4) a b := by
    intro r hr w hw hm
    have hr' : r ∈ Icc (101/100:ℝ) 6 := ⟨ha.trans hr.1,hr.2.le.trans hb⟩
    have hr₀ : 1 < r := by linarith [hr'.1]
    have he : w = e.Z r := by
      exact hw.2.antisymm (le_of_not_gt fun hlt =>
        (hm _ (feasible e _)).not_gt
          (e.score_increasing frameL_mem hr₀ hr'.2 hw (feasible e _) hlt))
    subst w
    have hL : 0 < lengthAt e r := e.L_pos hr₀.le (e.Z_nonneg _)
    have hL' := h.short' hr'
    let c := chargeAt e r
    have hX : |X frameL c| ≤ 3 := by
      have hh := X_mem frameL_mem (charge_mem' e hr₀.le)
      unfold c
      rw [abs_le]
      constructor <;> linarith [hh.1,hh.2]
    by_contra! hsmall
    have hg : |e.x r (e.Z r) - X frameL c| ≤ 5*s^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      change (e.x r (e.Z r) - X frameL c)^2/25 < s^4 at hsmall
      linarith only [hsmall]
    refine hn ⟨r,hr,?_⟩
    have hi : r-radius c = (e.x r (e.Z r)-X frameL c)*lengthAt e r +
        X frameL c*(lengthAt e r-Layer.L frameL 0 c) := by
      have he : e.x r (e.Z r)*lengthAt e r = r := div_mul_cancel₀ _ hL.ne'
      unfold radius Layer.radius
      linarith only [he]
    change |r-radius c| ≤ _
    rw [hi]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hL]
    have h₁ := mul_le_mul hg hL' hL.le (by positivity)
    have h₂ := mul_le_mul hX (h.length_error hr') (abs_nonneg _) (by norm_num)
    linarith only [h₁,h₂,hp.2.2.1,sq_nonneg s]
  have h₁ : ∀ w ∈ Icc 0 (e.Z b), e.tilted frameL (s^4) b w ≤
      log (e.Mg ρ)-s^4*log (e.A b) :=
    fun _ hw => sub_le_sub (h.score_bound frameL_mem
      ⟨ha.trans hab,by linarith [h.cut]⟩ hw) (le_refl _)
  have hh : scoreAt e a-s^4*log (e.A a) ≤ log (e.Mg ρ)-s^4*log (e.A b) :=
    e.tilted_compare frameL_mem h.small_tilt (by linarith) hab hx (feasible e _) h₁
  have hl : log (e.A b)-log (e.A a) ≤ s^4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < s^4)
    linarith only [hh,h.gap,at_middle (e := e) ⟨ha,hab.trans hb⟩]
  linarith only [hl,(h.charge_control ha hb hab).1,hc,hp.2.1,hp.2.2.1,hp.2.2.2.1,ht]

end Near
end HawkingRadiation.Stability
