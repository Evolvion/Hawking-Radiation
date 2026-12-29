import HawkingRadiation.WarmPrimitive

/-!
# Temperature envelope in horizon units

The radial support function below is the adjoint solution for evaluation
of r²g at a fixed target r. Its derivative reduces the two integrations
against dA to a comparison by the mean value theorem. Thus neither a
density for that measure nor differentiability at the horizon is needed.
-/
noncomputable section
namespace HawkingRadiation.Uniform
open MeasureTheory Set Real Filter Transfer
open scoped Topology

namespace Envelope

def support (e : Exterior) (r s : ℝ) :=
  r*s*e.g s+s*(r-s)*(e.A s*(1+2*e.P s))+e.A s*((r-s)^2-(r-1)^2)

def remainder (e : Exterior) (r s : ℝ) :=
  (r-s)^2-(r-1)^2 + s*e.f s*(4*r-5*s)

def excess (r : ℝ) := (max (2*r-3) 0)^2/16

variable {e : Exterior} {r s : ℝ}

lemma support_start (e : Exterior) (r : ℝ) : support e r 1 = e.τ*(r-1) := by
  rw [support,Exterior.g,e.horizon,Exterior.τ]
  ring

lemma support_end (e : Exterior) (r : ℝ) :
    support e r r = r^2*e.g r - e.A r*(r-1)^2 := by
  rw [support]
  ring

lemma support_cont (e : Exterior) (r : ℝ) : ContinuousOn (support e r) (Ici 1) := by
  have ha := e.cA
  have hf := e.cf
  have hp := e.cP
  unfold support Exterior.g
  fun_prop

theorem support_deriv (e : Exterior) (r : ℝ) (hs : 1 < s) :
    HasDerivAt (support e r)
      (remainder e r s * deriv e.A s - 2*(r-s)*e.A s*e.V s) s := by
  have hs₀ := zero_lt_one.trans hs
  have hf := e.f_pos hs
  have hid := hasDerivAt_id' s
  have h₁ := (hid.const_mul r).fun_mul (e.dg hs)
  have h₂ := (hid.fun_mul (hid.const_sub r)).fun_mul
    ((e.dA hs).fun_mul (((e.dP hs).const_mul 2).const_add 1))
  have h₃ := (e.dA hs).fun_mul (((hid.const_sub r).fun_pow 2).sub_const ((r-1)^2))
  refine ((h₁.fun_add h₂).fun_add h₃).congr_deriv ?_
  rw [(e.dA hs).deriv]
  unfold remainder Exterior.g Exterior.V
  norm_num
  field_simp
  ring

lemma support_comparison {a b C : ℝ} (e : Exterior)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r)
    (hc : ∀ s ∈ Ioo a b, remainder e r s ≤ C) :
    support e r b ≤ support e r a + C*(e.A b-e.A a) := by
  have hm : AntitoneOn (fun s => support e r s-C*e.A s) (Icc a b) := by
    have hu : Icc a b ⊆ Ici 1 := fun _ hs => ha.trans hs.1
    have hd (s : ℝ) (hs : s ∈ Ioo a b) : ∃ d,
        HasDerivAt (fun s => support e r s-C*e.A s) d s ∧ d ≤ 0 := by
      have hs' := ha.trans_lt hs.1
      have hd' := (e.dA hs').differentiableAt.hasDerivAt
      refine ⟨_,(support_deriv e r hs').fun_sub (hd'.const_mul C),?_⟩
      have hd₀ : 0 ≤ deriv e.A s := by
        rw [(e.dA hs').deriv]
        exact div_nonneg (mul_nonneg (e.A_pos hs'.le).le (e.U_nonneg hs'))
          (zero_lt_one.trans hs').le
      have ht := sub_nonneg.mpr (hs.2.le.trans hb)
      have hv := e.V_nonneg hs'.le
      have hp := e.A_pos hs'.le
      refine sub_nonpos.mpr ((sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (hc _ hs) hd₀))
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (((support_cont e r).mono hu).sub (continuousOn_const.mul (e.cA.mono hu)))
    · rw [interior_Icc]
      exact fun _ hs => (hd _ hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,hd',hh⟩ := hd _ hs
      exact hd'.deriv.trans_le hh
  linarith only [hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

lemma active (hs : 1 < s) (hr : s ≤ r) (hp : 0 < remainder e r s) :
    0 < 4*r-5*s ∧ 4*s < 2*r+1 ∧ remainder e r s ≤ (s-1)*(2*r+1-4*s) := by
  have h₀ := zero_lt_one.trans hs
  have hf := e.f_pos hs
  have hd : 0 < 4*r-5*s := by
    by_contra! h
    unfold remainder at hp
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos h₀ hf).le h,
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs.le)]
  have he : s*e.f s ≤ s-1 := by
    have hh := e.f_upper hs.le
    rw [le_sub_comm,div_le_iff₀ h₀] at hh
    linarith
  have hh : remainder e r s ≤ (s-1)*(2*r+1-4*s) := by
    unfold remainder
    linarith only [mul_le_mul_of_nonneg_right he hd.le]
  refine ⟨hd,?_,hh⟩
  have := pos_of_mul_pos_right (hp.trans_le hh) (sub_nonneg.mpr hs.le)
  linarith

lemma remainder_bound (e : Exterior) (hs : 1 < s) (hr : s ≤ r) :
    remainder e r s ≤ excess r := by
  have hx : 0 ≤ excess r := by unfold excess; positivity
  rcases le_or_gt (remainder e r s) 0 with h|h
  · exact h.trans hx
  obtain ⟨_,hb,hc⟩ := active hs hr h
  refine hc.trans ?_
  rw [excess,max_eq_left (by linarith)]
  nlinarith only [sq_nonneg (2*r+5-8*s)]

theorem coarse (e : Exterior) (hr : 1 ≤ r) :
    r^2*e.g r ≤ e.τ*(r-1)+e.A r*(r-1)^2+excess r*(e.A r-e.A 1) := by
  have he := support_comparison e le_rfl hr le_rfl
    (C := excess r) (fun _ hs => remainder_bound _ hs.1 hs.2.le)
  rw [support_start,support_end] at he
  linarith


lemma excess_small (hs : 1 < s) (hu : s ≤ 9/4) : excess s ≤ 9/80*(s-1) := by
  rcases le_total (2*s-3) 0 with h|h
  · rw [excess,max_eq_right h]; linarith
  rw [excess,max_eq_left h]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) h]

lemma polynomial (hs : 1 < s) (hr : s ≤ r) (hu : r ≤ 4) :
    (s-133/240)*(4*r-5*s) ≤ s*(2*r-s-1) := by
  rcases le_total s (133/120) with hh|hh
  · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hr),sq_nonneg (s-1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu),
      sq_nonneg (s-565/384)]

lemma inactive (hs : 1 < s) (hr : s ≤ r) (hu : r ≤ 4) (ha : 3*e.τ ≤ e.A s) :
    remainder e r s ≤ 0 := by
  by_contra! hp
  obtain ⟨hd,hb,_⟩ := active hs hr hp
  have hh : excess s ≤ 9/80*(s-1) := excess_small hs (by linarith)
  have he : s^2*e.f s ≤ (s-1)*(s-133/240) := by
    apply le_of_mul_le_mul_left _ (e.A_pos hs.le)
    have h₁ := coarse e hs.le
    unfold Exterior.g at h₁
    have h₂ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hs.le)
    have h₃ := mul_le_mul_of_nonneg_left hh (e.A_pos hs.le).le
    have h₄ := mul_nonneg (by unfold excess; positivity : 0 ≤ excess s) (e.A_pos le_rfl).le
    linarith only [h₁,h₂,h₃,h₄]
  have h₁ := mul_le_mul_of_nonneg_right he hd.le
  have h₂ := mul_le_mul_of_nonneg_left (polynomial hs hr hu) (sub_nonneg.mpr hs.le)
  unfold remainder at hp
  linarith only [h₁,h₂,mul_pos (zero_lt_one.trans hs) hp]

theorem inner (e : Exterior) (hr : 1 ≤ r) (hu : r ≤ 4) :
    r^2*e.g r ≤ e.τ*(r-1)+(r-1)^2+2*e.τ*excess r := by
  have ht : e.τ ≤ e.A 1 := by
    have hp : e.P 1 ≤ 0 := by rw [e.regular]; exact neg_nonpos.mpr (e.E_nonneg le_rfl)
    rw [Exterior.τ]
    exact mul_le_of_le_one_right (e.A_pos le_rfl).le (by linarith)
  have hx : 0 ≤ excess r := by unfold excess; positivity
  have hb : ∃ s ∈ Icc (1:ℝ) r, e.A s - e.A 1 ≤ 2*e.τ ∧ support e r r ≤ support e r s := by
    rcases le_total (e.A r) (3*e.τ) with h|h
    · exact ⟨r,right_mem_Icc.mpr hr,by linarith,le_rfl⟩
    suffices h : ∃ s ∈ Icc (1:ℝ) r, e.A s-e.A 1 ≤ 2*e.τ ∧ 3*e.τ ≤ e.A s by
      obtain ⟨s,hs,hh,hp⟩ := h
      refine ⟨s,hs,hh,?_⟩
      have hv := support_comparison e hs.1 hs.2 le_rfl (C := 0)
        (fun _ hx => inactive (hs.1.trans_lt hx.1) hx.2.le hu
          (hp.trans (e.lapse_mono hs.1 (hs.1.trans hx.1.le) hx.1.le)))
      simpa using hv
    rcases le_total (3*e.τ) (e.A 1) with h'|h'
    · exact ⟨1,left_mem_Icc.mpr hr,by linarith [e.temperature.1],h'⟩
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hr (e.cA.mono Icc_subset_Ici_self)
      (show 3*e.τ ∈ Icc (e.A 1) (e.A r) from ⟨h',h⟩)
    exact ⟨s,hs,by linarith,he.ge⟩
  obtain ⟨s,hs,hh,hp⟩ := hb
  have he := support_comparison e le_rfl hs.1 hs.2
    (C := excess r) (fun _ ht => remainder_bound _ ht.1 (ht.2.le.trans hs.2))
  rw [support_start] at he
  rw [support_end] at hp
  linarith only [hp,he,mul_le_mul_of_nonneg_left hh hx,
    mul_le_of_le_one_left (sq_nonneg (r-1)) (e.lapse_le_one hr)]

theorem outer (e : Exterior) (hr : 4 ≤ r) :
    e.g r ≤ 1 - (7/4-49*e.τ/32)/r := by
  have hi := inner e (r := 4) (by norm_num) le_rfl
  norm_num [excess] at hi
  have hm := e.optical_mass_mono (show (4:ℝ) ∈ Ici 1 by norm_num)
    (show r ∈ Ici 1 by exact le_trans (by norm_num) hr) hr
  unfold Exterior.Mg at hm
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  linarith

end Envelope

def profile (τ r : ℝ) :=
  let u := 1-1/r
  min u (if r ≤ 4 then u^2+τ*u*(1-u)+τ/8*(max (3*u-1) 0)^2
    else 1-(7/4-49*τ/32)/r)

theorem speed_profile (e : Exterior) {r : ℝ} (hr : 1 < r) : e.g r ≤ profile e.τ r := by
  refine le_min ((e.speed_bounds hr).2.1.trans (e.speed_bounds hr).2.2) ?_
  by_cases hh : r ≤ 4
  · rw [ite_eq_left hh]
    have hr' := zero_lt_one.trans hr
    have h₁ := Envelope.inner e hr.le hh
    have he : max (3*(1-1/r)-1) 0 = max (2*r-3) 0/r := by
      rw [← max_div_div_right hr'.le,zero_div,show 3*(1-1/r)-1=(2*r-3)/r by field_simp; ring]
    rw [he]
    unfold Envelope.excess at h₁
    rw [mul_comm (2:ℝ) r] at h₁
    field_simp
    linarith
  · rw [ite_eq_right hh]
    exact Envelope.outer e (le_of_not_ge hh)

end HawkingRadiation.Uniform
