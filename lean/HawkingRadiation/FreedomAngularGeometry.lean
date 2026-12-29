import HawkingRadiation.FreedomCoreData
import HawkingRadiation.AngularBarrier

/-!
# The angular barrier after inserting the thin layer

The displaced virtual core gives the centrifugal barrier up to radius
5/2. The mass bound suffices across the main matter layer. There is
room to keep the vacuum cut at 6 after the change of radial units.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom
open Angular

structure Barrier (e : Exterior) (α μ : ℝ) : Prop where
  positive : 0 < α
  unit : α ≤ 1
  mass : μ ∈ Icc (0:ℝ) 3
  tail : ∀ r, 6 ≤ r → e.g r = 1-μ/r ∧ e.A r = 1
  increase : ∀ r ∈ Ioc (1:ℝ) (5/4), ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 ≤ d
  middle : ∀ r ∈ Icc (5/4:ℝ) 6, α ≤ e.A r ∧ α^2/2000 ≤ centrifugal e r

variable {e : Exterior} {δ α μ u R b r : ℝ}

private theorem early_vacuum (hδ : δ ∈ Ioc (0:ℝ) (1/4)) (hr : 5.9 ≤ r) :
    Layer.Fr lStar δ r = 1-Layer.B lStar δ 1/r ∧ Layer.Ar lStar δ r = 1 := by
  have hb : Layer.B lStar δ 1 ≤ 2 := (mul_le_of_le_one_right
    (show 0 ≤ 2-δ by linarith [hδ.2]) (exp_le_one_iff.mpr
      (Layer.T_integral_nonpos lStar_mem δ))).trans (sub_le_self _ hδ.1.le)
  have hc : Layer.rad lStar δ 1 < 5.9 := by
    have h := Support.X_mem lStar_mem (Layer.q_mem δ 1)
    simp only [Layer.rad,Layer.shape,Layer.stationary_profile,sub_self,mul_zero,add_zero]
    linarith only [h.2,mul_le_mul_of_nonneg_left hb
      (show 0 ≤ Support.X lStar (Layer.q δ 1) by linarith [h.1])]
  have hs : 1 < Layer.back lStar δ r := by
    apply (Layer.rad_strictMono lStar_mem hδ).lt_iff_lt.mp
    rw [Layer.rad_back lStar_mem hδ]
    exact hc.trans_le hr
  have he : Layer.Br lStar δ r = Layer.B lStar δ 1 :=
    (Layer.B_ends lStar_mem δ).2 _ hs.le
  have hq : Layer.qr lStar δ r = 0 := Layer.q_right δ hs.le
  refine ⟨?_,(Layer.A_ends lStar_mem δ).2 _ hs.le⟩
  change 1 - Layer.Br lStar δ r/r + Layer.Qr lStar δ r = _
  rw [Layer.Qr, Layer.pressureQ,id_eq,hq,zero_mul,zero_div,add_zero,he]

private theorem near_increase (h : Match e u R b) (hR : R ∈ Icc (0.99:ℝ) 1.01)
    (hv : Matched (reference u) α δ μ) (hr : r ∈ Ioc (1:ℝ) (5/4)) :
    ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 ≤ d := by
  rcases le_or_gt r b with hh|hh
  · exact h.increase r ⟨hr.1,hh⟩
  have hp := zero_lt_one.trans hr.1
  have h₀ : 0 < R := by linarith [hR.1]
  have hr' : r < 3*R := by linarith [hr.2,hR.1]
  let C := (reference u).A 1
  let d := C^2 * ((2*R-r)*2*(r-R)+(4*R-3*r)*R*δ)/r^5
  have hd : HasDerivAt (fun s => C^2*((s-R)*(s-R+R*δ))/s^4) d r := by
    have hi := (hasDerivAt_id' r).sub_const R
    refine (((hi.fun_mul (hi.add_const (R*δ))).const_mul (C^2)).fun_div
      ((hasDerivAt_id' r).fun_pow 4) (by positivity)).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioo_mem_nhds hh hr'] with s hs
    have hs' : s/R ∈ Icc (1:ℝ) 3 :=
      ⟨((one_lt_div h₀).mpr (h.before.trans hs.1)).le,(div_le_iff₀ h₀).mpr hs.2.le⟩
    have hs₀ := h₀.trans (h.before.trans hs.1)
    rw [centrifugal,Exterior.g,(h.outside _ hs.1.le).1,(h.outside _ hs.1.le).2.1,
      (hv.core _ hs').1,(hv.core _ hs').2,Layer.RN]
    unfold C
    field_simp
    ring
  · have h₁ : 0 < 2*R-r := by linarith [hR.1,hr.2]
    have h₂ : 0 < 4*R-3*r := by linarith [hR.1,hr.2]
    have h₃ := sub_pos.mpr (h.before.trans hh)
    have hδ := hv.charge.1
    unfold d
    positivity

theorem Match.barrier (h : Match e u R b) (hR : R ∈ Icc (0.99:ℝ) 1.01)
    (hv : Matched (reference u) α δ μ)
    (hp : Layer.parameter lStar_mem u ∈ Ioc (0:ℝ) (1/4)) :
    ∃ M, Barrier e α M := by
  let q := Layer.parameter lStar_mem u
  let M := R*Layer.B lStar q 1
  have h₀ : 0 < R := by linarith [hR.1]
  have hm : M ∈ Icc (0:ℝ) 2.02 := by
    have ht : Layer.B lStar q 1 ≤ 2 := (mul_le_of_le_one_right
      (show 0 ≤ 2-q by unfold q; linarith [hp.2]) (exp_le_one_iff.mpr
        (Layer.T_integral_nonpos lStar_mem q))).trans (sub_le_self _ hp.1.le)
    have hh := Layer.B_pos lStar 1 (show q < 2 by unfold q; linarith [hp.2])
    exact ⟨mul_nonneg h₀.le hh.le, by unfold M; linarith [mul_le_mul_of_nonneg_left ht h₀.le,hR.2]⟩
  have ht (r : ℝ) (hr : 6 ≤ r) : e.f r = 1-M/r ∧ e.A r = 1 := by
    have hh : b ≤ r := by linarith [h.join.2]
    have hs : 5.9 ≤ r/R := (le_div_iff₀ h₀).mpr (by linarith [hR.2])
    have he := early_vacuum hp hs
    rw [(h.outside r hh).1,(h.outside r hh).2.1,reference,Function.comp_apply,
      Layer.family_eq lStar_mem hp]
    refine ⟨he.1.trans ?_,he.2⟩
    unfold M q
    rw [div_div_eq_mul_div,mul_comm _ R]
  refine ⟨M,hv.positive,hv.unit,⟨hm.1,by linarith [hm.2]⟩,?_,fun _ hr => near_increase h hR hv hr,?_⟩
  · intro r hr
    exact ⟨by rw [Exterior.g,(ht r hr).1,(ht r hr).2,one_mul],(ht r hr).2⟩
  intro r hr
  have hr₀ : 0 < r := by linarith [hr.1]
  have hr' : b ≤ r := by linarith [hr.1,h.join.2]
  have hs : 1 ≤ r/R := (one_le_div h₀).mpr (h.before.le.trans hr')
  have ha : α ≤ e.A r := by
    rw [(h.outside _ hr').2.1]
    exact hv.floor.trans ((reference u).lapse_mono (mem_Ici.mpr le_rfl) hs hs)
  have hf : 1/36 ≤ e.f r := by
    rcases le_total r (5/2) with hu|hu
    · have hq : r/R ≤ 3 := (div_le_iff₀ h₀).mpr (by linarith [hR.1])
      rw [(h.outside _ hr').1,(hv.core _ ⟨hs,hq⟩).1,Layer.RN]
      have h₁ : 1/6 ≤ 1-1/(r/R) := by field_simp; linarith [hR.2,hr.1]
      have h₂ : 1/6 ≤ 1-(1-δ)/(r/R) := by
        field_simp
        linarith [hR.2,hr.1,mul_nonneg hv.charge.1.le h₀.le]
      exact (by norm_num : (1:ℝ)/36 ≤ 1/6*(1/6)).trans
        (mul_le_mul h₁ h₂ (by norm_num) (by linarith))
    · have hh := e.mass_mono (show r ∈ Ici (1:ℝ) by simp; linarith)
        (show (6:ℝ) ∈ Ici (1:ℝ) by norm_num) hr.2
      unfold Exterior.M at hh
      rw [(ht 6 le_rfl).1] at hh
      apply le_of_mul_le_mul_left _ hr₀
      linarith [hm.2]
  refine ⟨ha,?_⟩
  rw [centrifugal,Exterior.g,← mul_assoc,← sq]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hv.positive.le ha 2) hf
      (by norm_num) (sq_nonneg _)) (sq_nonneg r))
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le hr.2 2) (sq_nonneg α),sq_nonneg α]

end HawkingRadiation.Freedom
