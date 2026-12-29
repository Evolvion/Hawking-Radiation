import HawkingRadiation.StabilityTransport

/-! # Location of the layer at the cube-root scale -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

namespace SmallDefect
variable (h : SmallDefect e a ρ t)
include h

theorem must_approach (hx : a ≤ x) (hy : y ≤ 6) (hxy : x ≤ y)
    (hc : 50*t^2 ≤ chargeAt e x-chargeAt e y) :
    ∃ r ∈ Ico x y, |r-radius (chargeAt e r)| ≤ 20*t^2 := by
  have ht := h.pos
  by_contra hn
  have hx' : e.Separated frameL (t^4) x y := by
    intro r hr w hw hm
    have hr' : r ∈ Icc a 6 := ⟨hx.trans hr.1,hr.2.le.trans hy⟩
    have hr₀ := h.start.trans_le hr'.1
    have he : w = e.Z r := by
      exact hw.2.antisymm (le_of_not_gt fun hlt =>
        (hm _ (feasible e _)).not_gt
          (e.score_increasing frameL_mem hr₀ hr'.2 hw (feasible e _) hlt))
    subst w
    exact le_of_not_gt fun hbad => hn ⟨r,hr,h.near_radius hr' hbad⟩
  have h₁ : ∀ w ∈ Icc 0 (e.Z y), e.tilted frameL (t^4) y w ≤
      log (e.Mg ρ)-t^4*log (e.A y) :=
    fun _ hw => sub_le_sub (h.score_bound ⟨hx.trans hxy,by linarith [h.large]⟩ hw)
      (le_refl _)
  have hs : t^4 ≤ frameL := by
    linarith only [pow_le_of_le_one ht.le h.unit (by decide : (4:ℕ) ≠ 0),h.small,frameL_mem.1]
  have hh : scoreAt e x-t^4*log (e.A x) ≤ log (e.Mg ρ)-t^4*log (e.A y) :=
    e.tilted_compare frameL_mem hs (h.start.trans_le hx) hxy hx' (feasible e _) h₁
  have hl : log (e.A y)-log (e.A x) ≤ t^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < t^4)
    linarith only [hh,h.gap,h.middle ⟨hx,hxy.trans hy⟩]
  linarith only [hl,(h.charge_control hx hy hxy).1,hc,sq_pos_of_pos ht]

theorem contact_right (hr : r ∈ Icc a 6) (hc : 51*t^2 ≤ chargeAt e r) :
    ∃ x ∈ Icc r 6, chargeAt e r-51*t^2 ≤ chargeAt e x ∧
      |x-radius (chargeAt e x)| ≤ 20*t^2 := by
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hr.2
    (h.continuous_charge.mono (Icc_subset_Icc hr.1 le_rfl))
    (show chargeAt e r-50*t^2 ∈ Icc (chargeAt e 6) (chargeAt e r) by
      constructor <;> linarith [h.right_charge,sq_nonneg t])
  obtain ⟨x,hx,hx'⟩ := h.must_approach hr.1 hy.2 hy.1 (by linarith)
  have hu := (h.charge_control (hr.1.trans hx.1) hy.2 hx.2.le).2
  exact ⟨x,⟨hx.1,hx.2.le.trans hy.2⟩,by linarith,hx'⟩

theorem contact_left (hr : r ∈ Icc a 6) (hc : chargeAt e r ≤ 1/4-51*t^2) :
    ∃ x ∈ Icc a r, chargeAt e x ≤ chargeAt e r+51*t^2 ∧
      |x-radius (chargeAt e x)| ≤ 20*t^2 := by
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hr.1
    (h.continuous_charge.mono (Icc_subset_Icc le_rfl hr.2))
    (show chargeAt e r+50*t^2 ∈ Icc (chargeAt e r) (chargeAt e a) by
      constructor <;> linarith [h.left_charge,sq_nonneg t])
  obtain ⟨x,hx,hx'⟩ := h.must_approach hy.1 hr.2 hy.2 (by linarith)
  have hu := (h.charge_control hy.1 (hx.2.le.trans hr.2) hx.1).2
  exact ⟨x,⟨hy.1.trans hx.1,hx.2.le⟩,by linarith,hx'⟩

end SmallDefect

def inverseSlope : ℝ := radius_decrease.choose

theorem inverseSlope_pos : 0 < inverseSlope := radius_decrease.choose_spec.1

def locationFactor := 51 + 100/inverseSlope

theorem locationFactor_lower : 51 ≤ locationFactor :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) inverseSlope_pos.le)

theorem radius_gap (hx : x ∈ Icc (0:ℝ) (1/4)) (hy : y ∈ Icc (0:ℝ) (1/4))
    (hxy : locationFactor*t^2 ≤ y-x+51*t^2) : 100*t^2 ≤ radius x-radius y := by
  have hp := inverseSlope_pos
  have hh : (100*t^2)/inverseSlope ≤ y-x := by
    rw [mul_div_right_comm]
    unfold locationFactor at hxy
    linarith
  have hx' : x ≤ y := by linarith only [hh,show 0 ≤ (100*t^2)/inverseSlope by positivity]
  exact ((div_le_iff₀' hp).mp hh).trans (radius_decrease.choose_spec.2 x hx y hy hx')

theorem SmallDefect.charge_estimate (h : SmallDefect e a ρ t) (hr : r ∈ Icc a 6) :
    |chargeAt e r-Fixed.charge r| ≤ locationFactor*t^2 := by
  have ht := sq_pos_of_pos h.pos
  have hK := mul_le_mul_of_nonneg_right locationFactor_lower ht.le
  have he := charge_mem' e (h.start.le.trans hr.1)
  rw [abs_sub_le_iff]
  constructor
  · by_contra! hbad
    obtain ⟨x,hx,hx',hu⟩ := h.contact_right hr (by linarith [(Fixed.mem r).1])
    have hg := radius_gap (t := t) (Fixed.mem r)
      (charge_mem' e ((h.start.le.trans hr.1).trans hx.1)) (by linarith)
    have hv := Fixed.outside (show Fixed.charge r < 1/4 by linarith [he.2])
    linarith only [hg,hx.1,(abs_le.mp hu).2,hv,ht]
  by_contra! hbad
  obtain ⟨x,hx,hx',hu⟩ := h.contact_left hr (by linarith [(Fixed.mem r).2])
  have hg := radius_gap (t := t) (charge_mem' e (h.start.le.trans hx.1))
    (Fixed.mem r) (by linarith)
  have hv := Fixed.inside (show 0 < Fixed.charge r by linarith [he.1])
  linarith only [hg,hx.2,(abs_le.mp hu).1,hv,ht]

end HawkingRadiation.Stability
