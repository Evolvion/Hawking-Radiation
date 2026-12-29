import HawkingRadiation.StabilityCurve
import HawkingRadiation.FiniteSupport
import HawkingRadiation.PerturbedSupport

/-! # Locating the lapse from the perturbed support

The two signs of the perturbation give a uniform estimate even at
the endpoints of the calibration interval. This argument uses no
regularity of a maximizing selector.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability
open Support

variable [Calibration]

def chargeAt (e : Exterior) (r : ℝ) := e.c r (e.Z r)
def lengthAt (e : Exterior) (r : ℝ) := e.L r (e.Z r)
def scoreAt (e : Exterior) (r : ℝ) := e.score frameL r (e.Z r)

structure Small (s : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/1000
  tiny : s ≤ 1/1000000
  location : ∀ c ∈ Icc (0:ℝ) (1/4), ∀ d ∈ Icc (0:ℝ) (1/4), s ≤ d-c →
    100*s^2 ≤ radius c-radius d

structure Near (e : Exterior) (ρ s : ℝ) : Prop extends Small s where
  cut : 60 ≤ ρ
  mass : e.Mg ρ ≤ 3
  gap : log (e.Mg ρ)-scoreAt e (101/100) ≤ s^8
  inner : |log (alpha e)-log frameA| ≤ s^4
  outer : |log (e.Mg ρ)-log frameM| ≤ s^4

variable {e f : Exterior} {ρ s a b r w : ℝ}

theorem eventually_small : ∀ᶠ s in 𝓝[>] (0:ℝ), Small s := by
  obtain ⟨v,hv,hr⟩ := radius_decrease
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/1000000),
    ht.eventually_lt_const (div_pos hv (by norm_num : (0:ℝ) < 100))] with s h hh hs
  change 0 < s at h
  change s < 1/1000000 at hh
  change s < v/100 at hs
  refine ⟨h,by linarith,hh.le,?_⟩
  intro c hc d hd hcd
  exact le_trans (by linarith only [mul_lt_mul_of_pos_right hs h] : 100*s^2 ≤ v*s)
    ((mul_le_mul_of_nonneg_left hcd hv.le).trans (hr c hc d hd (by linarith)))

omit [Calibration] in
theorem feasible (e : Exterior) (r : ℝ) : e.Z r ∈ Icc 0 (e.Z r) := ⟨e.Z_nonneg _,le_rfl⟩

omit [Calibration] in
theorem charge_mem' (e : Exterior) (hr : 1 ≤ r) :
    chargeAt e r ∈ Icc (0:ℝ) (1/4) := e.c_mem hr (feasible e _)

theorem log_lapse : log frameA = -G frameL (1/4) := by rw [frameA,core,log_exp]

theorem G_cap (hc : w ∈ Icc (0:ℝ) (1/4)) : G frameL w ≤ G frameL (1/4) := by
  have hg := (G_increase hc (right_mem_Icc.mpr (by norm_num)) hc.2).1
  linarith [hc.2]

theorem K_cap (hc : w ∈ Icc (0:ℝ) (1/4)) : K frameL w ≤ K frameL (1/4) :=
  sub_nonneg.mp (K_increase hc (right_mem_Icc.mpr (by norm_num)) hc.2).1

omit [Calibration] in
theorem log_error {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : x ≤ b) (hv : y ≤ b) :
    |x-y| ≤ b*|log x-log y| := by
  have bound (z t : ℝ) (hz : 0 < z) (ht : 0 < t) (htb : t ≤ b) :
      t-z ≤ b * |log t-log z| := by
    have hh := log_le_sub_one_of_pos (div_pos hz ht)
    rw [log_div hz.ne' ht.ne'] at hh
    have ha := mul_le_mul_of_nonneg_right hh ht.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at ha
    have hb' := mul_le_mul_of_nonneg_left (le_abs_self (log t-log z)) ht.le
    linarith only [ha,hb',mul_le_mul_of_nonneg_right htb (abs_nonneg (log t-log z))]
  refine abs_le.mpr ⟨?_,bound _ _ hy hx hu⟩
  have hh := bound _ _ hx hy hv
  rw [abs_sub_comm (log y)] at hh
  linarith

namespace Near
variable (h : Near e ρ s)
include h

theorem powers : s^8 ≤ s^4 ∧ s^4 ≤ s^3 ∧ s^3 ≤ s^2/1000 ∧ s^2 ≤ s/1000 ∧ s^2 ≤ 1/1000000 := by
  have hs := h.pos
  have ht := h.small
  have hp : s ≤ 1 := by linarith
  refine ⟨pow_le_pow_of_le_one hs.le hp (by decide),pow_le_pow_of_le_one hs.le hp (by decide),
    ?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg s)]
  · nlinarith
  · nlinarith

omit h in
theorem at_middle (hr : r ∈ Icc (101/100:ℝ) 6) :
    scoreAt e (101/100) ≤ scoreAt e r := by
  have h₁ : 1 < r := by linarith [hr.1]
  exact e.score_compare frameL_mem (by norm_num) hr.1 (feasible e _) fun _ hw =>
    (e.score_increasing frameL_mem h₁ hr.2).monotoneOn hw (feasible e _) hw.2

theorem score_bound {l : ℝ} (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hr : r ∈ Icc (101/100:ℝ) ρ) (hw : w ∈ Icc 0 (e.Z r)) :
    e.score l r w ≤ log (e.Mg ρ) :=
  e.finite_support_sharp hl (by linarith [hr.1]) hr.2 hw h.cut h.mass

theorem short (hr : r ∈ Icc (101/100:ℝ) ρ) (hw : w ∈ Icc 0 (e.Z r)) :
    e.L r w ≤ 201/100 := by
  have hr' : 1 ≤ r := by linarith [hr.1]
  have hl := frameL_mem
  have ht := h.score_bound hl hr hw
  have ha := log_le_log (alpha_pos e) (e.lapse_mono (by norm_num : (101/100:ℝ) ∈ Ici (1:ℝ)) hr' hr.1)
  have hc := K_cap (e.c_mem hr' hw)
  have hi := (abs_le.mp h.inner).1
  rw [log_lapse] at hi
  have ho := (abs_le.mp h.outer).2
  rw [frameM,log_mass] at ho
  have hp := h.powers
  have h₁ : log (e.L r w) - log 2 ≤ 2*s^4 := by
    unfold Exterior.score at ht
    have hb : -G frameL (1/4)-s^4 ≤ log (e.A r) := by linarith
    linarith only [ht,hc,ho,mul_le_mul_of_nonneg_left hb (show 0 ≤ frameL by linarith [hl.1]),
      mul_le_mul_of_nonneg_right hl.2 (by positivity : 0 ≤ s^4),show 0 ≤ s^4 by positivity]
  have he := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 2) (e.L_pos hr' hw.1))
  rw [log_div (by norm_num) (e.L_pos hr' hw.1).ne'] at he
  have h₂ : (999/1000:ℝ) ≤ 2/e.L r w := by
    linarith only [h₁,he,hp.2.1,hp.2.2.1,hp.2.2.2.2]
  linarith only [(le_div_iff₀ (e.L_pos hr' hw.1)).mp h₂]

theorem lapse_coordinate (hr : r ∈ Icc (101/100:ℝ) 6) :
    |log (e.A r)+G frameL (chargeAt e r)| ≤ 2*s^3 := by
  have hr₀ : 1 < r := by linarith [hr.1]
  have hp := h.pos
  have hm : log (e.Mg ρ)-scoreAt e r ≤ s^8 := by
    linarith only [at_middle (e := e) hr,h.gap]
  have hpw := h.powers
  have hs : s^4 ≤ 1/10000 := by
    linarith only [hpw.2.1,hpw.2.2.1,hpw.2.2.2.2]
  have ht : -1 ≤ log (e.A r) := by
    have hu := (abs_le.mp h.inner).1
    rw [log_lapse] at hu
    have h₀ := log_le_log (alpha_pos e)
      (e.lapse_mono (by norm_num : (101/100:ℝ) ∈ Ici (1:ℝ)) hr₀.le hr.1)
    linarith only [hu,h₀,hs,(G_bounds frameL_mem (by norm_num : (0:ℝ) ≤ 1/4)).2]
  have aux (δ : ℝ) (hd : |δ| ≤ 1/10000) :
      δ*(log (e.A r)+G frameL (chargeAt e r)) + 1000000*δ^2*log (e.A r) ≤ s^8 := by
    have hh := e.perturbed_bound frameL_mem hd hr₀ (by linarith [hr.2,h.cut])
      (feasible e r) h.cut h.mass
    unfold scoreAt at hm
    unfold Exterior.perturbed at hh
    unfold chargeAt
    linarith only [hh,hm]
  have hu := aux (s^4) (by rwa [abs_of_nonneg (by positivity)])
  have hd := aux (-(s^4)) (by rwa [abs_neg,abs_of_nonneg (by positivity)])
  have h₁ := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s^8)
  have h₂ := mul_le_mul_of_nonneg_right h.tiny (by positivity : 0 ≤ s^7)
  have h₃ : 0 ≤ s^7 := by positivity
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < s^4)
  · linarith only [h₁,h₂,h₃,hd]
  · linarith only [h₁,h₂,h₃,hu]

end Near
end HawkingRadiation.Stability
