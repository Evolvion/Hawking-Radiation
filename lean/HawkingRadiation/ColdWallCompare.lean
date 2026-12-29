import HawkingRadiation.ColdWallSine

/-! # Comparison of true and piecewise constant radial speeds -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall.Slab
open Transfer Weyl

open ColdBox
variable {g : ℝ → ℝ} {a l A h₁ h r R K k t u v z p : ℝ}

variable {w : Wave g k (Ioi t)} {y : Wave (fun _ => h) K (Ioi 0)}

def ahead (w : Wave g k (Ioi t)) (r u v : ℝ) : Prop :=
  u ≤ w.u r ∧ w.v r ≤ 0 ∧ 0 ≤ w.v r*u-w.u r*v

theorem velocity {s : ℝ} {d : ℝ → ℝ} {w : Wave d k (Ioi s)} (hk : 0 < k)
    (hs : 0 ≤ s) (hr : s < r) (hrR : r ≤ R)
    (hg : ∀ x ∈ Icc r R, 0 < d x)
    (hv : w.v r ≤ 0) (hu : ∀ x ∈ Icc r R, 0 ≤ w.u x) : w.v R ≤ 0 := by
  have hm : AntitoneOn (fun x => x^2*w.v x) (Icc r R) := by
    apply anti_of_deriv (convex_Icc r R)
    intro x hx
    refine ⟨_,w.dflux (hr.trans_le hx.1),?_⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (by positivity) (hu x hx))) (hg x hx).le
  have he := hm (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos ((hs.trans_lt hr).trans_le hrR))
  exact he.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv)

theorem wronskian (hg : Speed g t) (hk : 0 < k) (hK : k ≤ K) (hh : 0 < h)
    (hr : t < r) (hrR : r ≤ R) (hf : ∀ x ∈ Icc r R, h ≤ g x)
    (ha : ahead w r (y.u r) (y.v r)) (hu : ∀ x ∈ Icc r R, 0 ≤ w.u x)
    (hy : ∀ x ∈ Icc r R, 0 < y.u x) (hv : y.v r ≤ 0) :
    0 ≤ w.v R*y.u R-w.u R*y.v R := by
  have hp := hg.radius_pos hr
  let f (x : ℝ) := x^2*(w.v x*y.u x-w.u x*y.v x)
  have hm : MonotoneOn f (Icc r R) := by
    apply mono_of_deriv (convex_Icc r R)
    intro x hx
    have hgx := hr.trans_le hx.1
    have hxp := hp.trans_le hx.1
    have hsub : Icc r x ⊆ Icc r R := Icc_subset_Icc_right hx.2
    have hv₁ := velocity hk hg.start hr hx.1
      (fun _ hs => hg.pos (hr.trans_le hs.1)) ha.2.1 (fun s hs => hu s (hsub hs))
    have hv₂ := velocity (hk.trans_le hK) le_rfl hp hx.1
      (fun _ _ => hh) hv (fun s hs => (hy s (hsub hs)).le)
    have h₀ := hg.pos hgx
    have hd := ((hasDerivAt_id' x).fun_pow 2).fun_mul
      (((w.dv hgx hxp).fun_mul (y.du hxp)).fun_sub ((w.du hgx).fun_mul (y.dv hxp hxp)))
    refine ⟨x^2*(K/h-k/g x)*(w.u x*y.u x+w.v x*y.v x),hd.congr_deriv ?_,?_⟩
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp
      ring
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (div_le_div₀
        (hk.trans_le hK).le hK hh (hf x hx)))) (add_nonneg (mul_nonneg (hu x hx) (hy x hx).le)
        (mul_nonneg_of_nonpos_of_nonpos hv₁ hv₂))
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (hp.trans_le hrR))
  exact (mul_nonneg (sq_nonneg _) ha.2.2).trans
    (hm (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR)

theorem compare_nonneg (hg : Speed g t) (hk : 0 < k) (hK : k ≤ K) (hh : 0 < h)
    (hr : t < r) (hrR : r ≤ R) (hf : ∀ x ∈ Icc r R, h ≤ g x)
    (ha : ahead w r (y.u r) (y.v r)) (hu : ∀ x ∈ Icc r R, 0 ≤ w.u x)
    (hy : ∀ x ∈ Icc r R, 0 < y.u x) (hv : y.v r ≤ 0) : ahead w R (y.u R) (y.v R) := by
  have hp := hg.radius_pos hr
  refine ⟨?_,velocity hk hg.start hr hrR
    (fun _ hs => hg.pos (hr.trans_le hs.1)) ha.2.1 hu,
    wronskian hg hk hK hh hr hrR hf ha hu hy hv⟩
  have hm : MonotoneOn (fun x => w.u x/y.u x) (Icc r R) := by
    apply mono_of_deriv (convex_Icc r R)
    intro x hx
    have hgx := hr.trans_le hx.1
    have hxp := hp.trans_le hx.1
    have hsub : Icc r x ⊆ Icc r R := Icc_subset_Icc_right hx.2
    have hv₂ := velocity (hk.trans_le hK) le_rfl hp hx.1
      (fun _ _ => hh) hv (fun s hs => (hy s (hsub hs)).le)
    have hw := wronskian hg hk hK hh hr hx.1 (fun s hs => hf s (hsub hs))
      ha (fun s hs => hu s (hsub hs)) (fun s hs => hy s (hsub hs)) hv
    refine ⟨_,(w.du hgx).fun_div (y.du hxp) (hy x hx).ne',div_nonneg ?_ (sq_nonneg _)⟩
    have h₁ := mul_nonneg (div_nonneg hk.le (hg.pos hgx).le) hw
    have h₂ := mul_nonneg (sub_nonneg.mpr (div_le_div₀
      (hk.trans_le hK).le hK hh (hf x hx))) (mul_nonneg (hu x hx) (neg_nonneg.mpr hv₂))
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  exact (one_le_div (hy R (right_mem_Icc.mpr hrR))).mp
    (((one_le_div (hy r (left_mem_Icc.mpr hrR))).mpr ha.1).trans
      (hm (left_mem_Icc.mpr hrR) (right_mem_Icc.mpr hrR) hrR))

theorem compare (hg : Speed g t) (hk : 0 < k) (hK : k ≤ K) (hh : 0 < h)
    (hr : t < r) (hrR : r ≤ R) (hf : ∀ x ∈ Icc r R, h ≤ g x)
    (ha : ahead w r (y.u r) (y.v r)) (hy : ∀ x ∈ Icc r R, 0 < y.u x) (hv : y.v r ≤ 0) :
    ∀ x ∈ Icc r R, ahead w x (y.u x) (y.v x) := by
  have hc : ContinuousOn w.u (Icc r R) :=
    fun _ hx => (w.du (hr.trans_le hx.1)).continuousAt.continuousWithinAt
  have hpos : 0 < w.u r := (hy r (left_mem_Icc.mpr hrR)).trans_le ha.1
  have he (x : ℝ) (hx : x ∈ Icc r R) (hu : ∀ s ∈ Icc r x, 0 ≤ w.u s) :
      ahead w x (y.u x) (y.v x) :=
    compare_nonneg hg hk hK hh hr hx.1 (fun s hs => hf s (Icc_subset_Icc_right hx.2 hs)) ha hu
      (fun s hs => hy s (Icc_subset_Icc_right hx.2 hs)) hv
  have hz (x : ℝ) (hx : x ∈ Icc r R) (hn : w.u x < 0) :
      ∃ s ∈ Icc r R ∩ w.u ⁻¹' ({0} : Set ℝ), s < x := by
    obtain ⟨z,hz,h0⟩ := intermediate_value_Icc' hx.1
      (hc.mono (Icc_subset_Icc_right hx.2)) (show (0:ℝ) ∈ Icc (w.u x) (w.u r)
        from ⟨hn.le,hpos.le⟩)
    exact ⟨z,⟨Icc_subset_Icc_right hx.2 hz,h0⟩,hz.2.lt_of_ne (by rintro rfl; linarith)⟩
  have hu : ∀ x ∈ Icc r R, 0 ≤ w.u x := by
    intro x hx
    by_contra! hneg
    obtain ⟨z,hz₀,_⟩ := hz x hx hneg
    have ht := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (X := ℝ) (x := 0)))
      inter_subset_left
    obtain ⟨s,⟨hs,hfs⟩,hmin⟩ := ht.exists_isLeast ⟨z,hz₀⟩
    change w.u s = 0 at hfs
    have hb : ∀ y ∈ Icc r s, 0 ≤ w.u y := by
      intro y hy'
      by_contra! hn
      obtain ⟨p,hp,h₀⟩ := hz y (Icc_subset_Icc_right hs.2 hy') hn
      exact h₀.not_ge ((hmin hp).trans' hy'.2)
    exact (hy s hs).not_ge ((he s hs hb).1.trans hfs.le)
  exact fun x hx => he x hx (fun s hs => hu s (Icc_subset_Icc_right hx.2 hs))

end HawkingRadiation.Uniform.ColdWall.Slab
