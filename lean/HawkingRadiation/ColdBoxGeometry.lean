import HawkingRadiation.WarmEnvelope
import HawkingRadiation.FarGeometry

/-! # The two inner dip inequalities and the outer dip inequality

A monotone primitive proves the second inner bound without interchanging
Stieltjes integrals. The dip term cancels the undifferentiated source.
-/
open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox
open Transfer

variable {e : Exterior} {t R r d D : ℝ}

private def coeff (d r : ℝ) := 4/(3*r^2) + 2*r/(3*d^3)
private def bump (d r : ℝ) := 1/(3*r^3) - 1/(3*d^3)
private def prim (e : Exterior) (R d r : ℝ) :=
  (e.A r-e.g r)/r^2 - bump d r * e.dip r - coeff d R * e.A r

private lemma coeff_anti (hR : 0 < R) (hr : R ≤ r) (hd : r ≤ d) :
    coeff d r ≤ coeff d R := by
  have hr' := hR.trans_le hr
  have hd' := hr'.trans_le hd
  unfold coeff
  field_simp
  have hh : r*R^2 ≤ d^3 :=
    calc r*R^2 ≤ d*d^2 := by gcongr; exact hr.trans hd
         _ = _ := by ring
  have hk : 0 ≤ 2*d^3*(r+R)-r^2*R^2 := by
    linarith only [mul_le_mul_of_nonneg_left hh hr'.le,show 0 ≤ d^3*r by positivity,
      show 0 ≤ d^3*R by positivity]
  linarith only [mul_nonneg (sub_nonneg.mpr hr) hk]

private lemma dbump (d : ℝ) (hr : 0 < r) :
    HasDerivAt (bump d) (-(1/r^4)) r := by
  refine (((hasDerivAt_const r (1:ℝ)).fun_div (((hasDerivAt_id' r).fun_pow 3).const_mul 3)
    (by positivity)).sub_const _).congr_deriv ?_
  field_simp
  ring

private lemma ddelta (e : Exterior) (hr : 1 < r) :
    HasDerivAt (fun r => (e.A r-e.g r)/r^2)
      ((1+e.f r)*deriv e.A r/r^2-e.dip r/r^4) r := by
  have hr' := zero_lt_one.trans hr
  have hf := e.f_pos hr
  refine (((e.dA hr).fun_sub (e.dg hr)).fun_div ((hasDerivAt_id' r).fun_pow 2)
    (by positivity)).congr_deriv ?_
  rw [(e.dA hr).deriv]
  unfold Exterior.g Exterior.dip
  field_simp
  ring

private lemma prim_anti (e : Exterior) (hR : 1 < R) : AntitoneOn (prim e R d) (Icc R d) := by
  have hR' := zero_lt_one.trans hR
  have hdiff (r : ℝ) (hr : r ∈ Icc R d) : ∃ v, HasDerivAt (prim e R d) v r ∧ v ≤ 0 := by
    have hh := hR.trans_le hr.1
    have hr' := zero_lt_one.trans hh
    have hd := hr'.trans_le hr.2
    have hA := (e.dA hh).differentiableAt.hasDerivAt
    refine ⟨_,((ddelta e hh).fun_sub ((dbump d hr').fun_mul (e.dip_identity hh))).fun_sub
      (hA.const_mul _),?_⟩
    have hu : 0 ≤ deriv e.A r := by
      rw [(e.dA hh).deriv]
      exact div_nonneg (mul_nonneg (e.A_pos hh.le).le (e.U_nonneg hh)) hr'.le
    have he : 0 ≤ e.E r + e.S r := by linarith [(abs_le.mp (e.tangential hh.le)).1]
    have hb : 0 ≤ bump d r := sub_nonneg.mpr (by gcongr; exact hr.2)
    have hc : (1+e.f r)/r^2 - 2*r*bump d r ≤ coeff d R := by
      refine le_trans ?_ (coeff_anti hR' hr.1 hr.2)
      unfold coeff bump
      field_simp
      linarith only [mul_le_mul_of_nonneg_right (e.f_lt_one hh.le).le (show 0 ≤ d^3 by positivity)]
    rw [mul_div_right_comm,div_eq_mul_inv (e.dip r),one_div]
    linarith only [mul_le_mul_of_nonneg_right hc hu,
      mul_nonneg hb (mul_nonneg (e.A_pos hh.le).le he)]
  refine antitoneOn_of_deriv_nonpos (convex_Icc R d)
    (fun r hr => (hdiff r hr).choose_spec.1.continuousAt.continuousWithinAt) ?_ ?_
  · exact fun r hr => (hdiff r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro r hr
    obtain ⟨v,hv,hv'⟩ := hdiff r (interior_subset hr)
    rwa [hv.deriv]

private lemma dip_coeff (e : Exterior) (hR : 1 < R) (hd : R ≤ d) :
    (1-e.g d)/d^2 ≤ coeff d R * (1-e.g R) := by
  have hh := prim_anti e (d := d) hR (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
  have hR' := zero_lt_one.trans hR
  have hd' := hR'.trans_le hd
  have h₀ : 0 ≤ bump d R := sub_nonneg.mpr (by gcongr)
  have hc : 1/R^2 ≤ coeff d R := by
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 2*R/(3*d^3)))
    field_simp
    norm_num
  have hb : 1/d^2 ≤ coeff d R := le_trans (by gcongr) hc
  have hv : e.g R ≤ e.A R :=
    mul_le_of_le_one_right (e.A_pos hR.le).le (e.f_lt_one hR.le).le
  unfold prim at hh
  rw [show bump d d = 0 by simp [bump],zero_mul] at hh
  have hy := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (e.lapse_le_one (hR.le.trans hd)))
  have hz := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)
  simp only [div_eq_mul_inv] at hh hy hz ⊢
  linarith only [hh,hy,hz,mul_nonneg h₀ (e.dip_pos hR.le).le]

theorem dip_inner (ht : 0 < t) (hR : t < R) (hd : R ≤ d)
    (hg : thermal e t d ≤ 1-D) :
    3*D*(R/d)^2 ≤ (4+2*(R/d)^3)*(1-thermal e t R) := by
  have hR' := ht.trans hR
  have hd' := hR'.trans_le hd
  have hh := dip_coeff e ((one_lt_div ht).mpr hR) (div_le_div_of_nonneg_right hd ht.le)
  unfold thermal at hg ⊢
  have hu := (div_le_div_of_nonneg_right (show D ≤ 1-e.g (d/t) by linarith)
    (sq_nonneg _)).trans hh
  unfold coeff at hu
  field_simp at hu ⊢
  linarith only [hu]

theorem dip_square (ht : 0 < t) (hR : t < R) (hd : R ≤ d)
    (hg : thermal e t d ≤ 1-D) :
    D*(R/d)^2 ≤ 1-(thermal e t R)^2 := by
  have hR' := ht.trans hR
  have hd' := hR'.trans_le hd
  have hh := Far.q_anti e ht (mem_Ioi.mpr hR) (mem_Ioi.mpr (hR.trans_le hd)) hd
  have ha := Far.A_bounds e ht (hR.trans_le hd)
  have hb := Far.f_bounds e ht hR
  have hc := (thermal_speed e ht).pos (hR.trans_le hd)
  have he : D ≤ Far.δ e t d := by
    have hu := mul_le_of_le_one_left hc.le ha.2
    change Far.A e t d * (Far.A e t d * Far.f e t d) ≤ Far.A e t d * Far.f e t d at hu
    change Far.A e t d * Far.f e t d ≤ _ at hg
    unfold Far.δ
    linarith only [hu,hg]
  have hf : Far.δ e t R ≤ 1-(thermal e t R)^2 := by
    change _ ≤ 1-(Far.A e t R * Far.f e t R)^2
    unfold Far.δ
    rw [mul_pow]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_of_le_one hb.1.le hb.2.le
      (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)) _
  have hx := ((div_le_div_of_nonneg_right he (sq_nonneg d)).trans hh).trans
    (div_le_div_of_nonneg_right hf (sq_nonneg R))
  field_simp at hx ⊢
  linarith only [hx]

theorem dip_outer (ht : 0 < t) (hd : t < d) (hR : d ≤ R)
    (hg : thermal e t d ≤ 1-D) :
    D*d ≤ (1-thermal e t R)*R := by
  have hh := e.optical_mass_mono ((one_lt_div ht).mpr hd).le
    ((one_lt_div ht).mpr (hd.trans_le hR)).le (div_le_div_of_nonneg_right hR ht.le)
  unfold Exterior.Mg at hh
  unfold thermal at hg ⊢
  have hh' := mul_le_mul_of_nonneg_left hh ht.le
  have hd' := ht.trans hd
  field_simp at hh'
  linarith only [hh',mul_le_mul_of_nonneg_left hg hd'.le]

/-- The ceiling for a tested dip at an unknown point of [L,H].
The rational form keeps all comparisons free of square roots. -/
def Dip (g : ℝ → ℝ) (t L H D : ℝ) : Prop :=
  0 ≤ L ∧ 0 ≤ D ∧ ∃ d ∈ Icc L H, t < d ∧ g d ≤ 1-D

def Covers (L H D l r w : ℝ) : Prop :=
  (H ≤ l ∨ (1-w^2)*H^2 ≤ D*l^2 ∨ (1-w)*(4*H^3+2*l^3) ≤ 3*D*l^2*H) ∧
  (r ≤ L ∨ (1-w)*r ≤ D*L)

private theorem inner_cover {H w : ℝ} (ht : 0 < t) (hR : t < R)
    (hd : R ≤ d) (hg : thermal e t d ≤ 1-D) (hH : d ≤ H) (hw : w ≤ 1)
    (hl : 0 < r) (hr : r ≤ R)
    (hc : (1-w)*(4*H^3+2*r^3) ≤ 3*D*r^2*H) :
    thermal e t R ≤ w := by
  have hR' := ht.trans hR
  have hd' := hR'.trans_le hd
  have hH' := hd'.trans_le hH
  let x := r/H
  let y := R/d
  have hx : 0 < x := by unfold x; positivity
  have hxy : x ≤ y := by unfold x y; gcongr
  have hy : y ≤ 1 := (div_le_one hd').mpr hd
  have he : (1-w)*(4+2*x^3) ≤ 3*D*x^2 := by
    unfold x
    field_simp
    linarith only [hc]
  have hcmp : (4+2*y^3)*x^2 ≤ (4+2*x^3)*y^2 := by
    have hh : x^2*y^2 ≤ y := by
      exact (mul_le_of_le_one_left (sq_nonneg y) (pow_le_one₀ hx.le (hxy.trans hy))).trans
        (sq_le (hx.le.trans hxy) hy)
    linarith only [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 4*(x+y)-2*x^2*y^2 by linarith)]
  have he' : (1-w)*(4+2*y^3) ≤ 3*D*y^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
    linarith only [mul_le_mul_of_nonneg_left hcmp (sub_nonneg.mpr hw),
      mul_le_mul_of_nonneg_right he (sq_nonneg y)]
  have hi := dip_inner ht hR hd hg
  have hy' := hx.trans_le hxy
  apply le_of_mul_le_mul_left _ (show 0 < 4+2*y^3 by positivity)
  unfold y at *
  linarith only [he',hi]

theorem Dip.bound {L H l w : ℝ} (ht : 0 < t) (hl : t < l)
    (h : Dip (thermal e t) t L H D) (hw : 0 ≤ w) (hc : Covers L H D l r w)
    (hR : R ∈ Ioo l r) : thermal e t R ≤ w := by
  rcases h with ⟨hl',hD,d,⟨hL,hH⟩,hd,hg⟩
  have hR' := hl.trans hR.1
  have hpos := ht.trans hR'
  have hu := (thermal_speed e ht).le hR'
  by_cases hh : 1 ≤ w
  · exact hu.trans hh
  have hw' := (lt_of_not_ge hh).le
  rcases le_total R d with he|he
  · rcases hc.1 with h|h|h
    · exact ((hH.trans h).not_gt (hR.1.trans_le he)).elim
    · have hH' := (ht.trans hd).trans_le hH
      have hh : 1-w^2 ≤ D*(l/H)^2 := by field_simp; linarith only [h]
      have hd' := ht.trans hd
      have hl'' := ht.trans hl
      have hi := dip_square ht hR' he hg
      have hx : D*(l/H)^2 ≤ D*(R/d)^2 := by gcongr; exact hR.1.le
      nlinarith only [hh.trans (hx.trans hi),hw,sq_nonneg (thermal e t R-w)]
    · exact inner_cover ht hR' he hg hH hw' (ht.trans hl) hR.1.le h
  · rcases hc.2 with h|h
    · exact ((h.trans hL).not_gt (he.trans_lt hR.2)).elim
    have h₁ := mul_le_mul_of_nonneg_left hR.2.le (sub_nonneg.mpr hw')
    have h₂ := mul_le_mul_of_nonneg_left hL hD
    apply le_of_mul_le_mul_right _ hpos
    linarith only [h₁,h,h₂,dip_outer ht hd he hg]

structure Wall (g : ℝ → ℝ) (t a : ℝ) : Prop where
  start : t < a
  order : a ≤ 0.15
  speed : g a = 0.35
  floor : ∀ r ∈ Icc a 0.15, 0.35 ≤ g r
  ratio : (t/a)^2 ≤ 0.193

theorem exists_wall (ht : 0 < t) (ht' : t ≤ 0.0088) (hτ : e.τ ≤ 0.11)
    (hu : 0.35 ≤ thermal e t 0.15) :
    ∃ a : ℝ, Wall (thermal e t) t a := by
  let S := {r | r ∈ Icc (2.28*t) 0.15 ∧ thermal e t r = 0.35}
  have hh : thermal e t (2.28*t) ≤ 0.35 := by
    rw [thermal,mul_div_cancel_right₀ _ ht.ne']
    refine (speed_profile e (by norm_num)).trans ((min_le_right _ _).trans ?_)
    norm_num
    linarith
  have ha : t < 2.28*t := by linarith
  have hb : 2.28*t ≤ 0.15 := by linarith
  have hc : ContinuousOn (thermal e t) (Icc (2.28*t) 0.15) :=
    fun r hr => ((thermal_speed e ht).diff (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) (fun _ hx => hx.1)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hb hc (show 0.35 ∈ _ from ⟨hh,hu⟩)
  obtain ⟨a,⟨⟨hl,hu'⟩,hs⟩,hm⟩ := hs.exists_isGreatest ⟨r,hr,he⟩
  refine ⟨a,ha.trans_le hl,hu',hs,?_,?_⟩
  · intro R hR
    by_contra! h
    obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hR.2
      (hc.mono (Icc_subset_Icc_left (hl.trans hR.1))) (show 0.35 ∈ _ from ⟨h.le,hu⟩)
    have hza := hm (show z ∈ S from ⟨⟨(hl.trans hR.1).trans hz.1,hz.2⟩,hz'⟩)
    have hRa := le_antisymm (hz.1.trans hza) hR.1
    exact h.ne (hRa ▸ hs)
  · have hpos := ht.trans (ha.trans_le hl)
    have hq : t/a ≤ 1/2.28 := (div_le_div_iff₀ hpos (by norm_num)).mpr (by linarith)
    exact (pow_le_pow_left₀ (by positivity) hq 2).trans (by norm_num)

end HawkingRadiation.Uniform.ColdBox
