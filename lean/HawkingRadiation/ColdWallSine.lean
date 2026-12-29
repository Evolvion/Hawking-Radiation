import HawkingRadiation.ColdWallSlab

/-! # Positivity between consecutive comparison points -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall.Slab
open Transfer Weyl

open ColdBox
variable {g : ℝ → ℝ} {a l A h₁ h r R K k t u v z p : ℝ}

theorem sin_tangent {d : ℝ} (hd : d ∈ Icc 0 π) : d*cos d ≤ sin d := by
  have hm : MonotoneOn (fun x => sin x - x*cos x) (Icc 0 π) := by
    apply mono_of_deriv (convex_Icc 0 π)
    intro x hx
    refine ⟨_,(hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_cos x)),?_⟩
    linarith [mul_nonneg hx.1 (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
  have he := hm (left_mem_Icc.mpr pi_pos.le) hd hd.1
  simp only [sin_zero,zero_mul,sub_zero] at he
  exact sub_nonneg.mp he

theorem arc_positive (hK : 0 < K) (hh : 0 < h) {x b c : ℝ}
    (hb : 0 ≤ b) (hd : K*(R-r)/h ≤ 2.81) (hy : 0 < arc r K h b c R)
    (hx : x ∈ Ioc r R) : 0 < arc r K h b c x := by
  let d := K*(R-r)/h
  let s := K*(x-r)/h
  have hs : 0 < s := div_pos (mul_pos hK (sub_pos.mpr hx.1)) hh
  have hsd : s ≤ d := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hK.le) hh.le
  have hdπ : d < π := hd.trans_lt (by linarith [pi_gt_three])
  have hsπ := sin_pos_of_pos_of_lt_pi hs (hsd.trans_lt hdπ)
  apply pos_of_mul_pos_right _ (sin_pos_of_pos_of_lt_pi (hs.trans_le hsd) hdπ).le
  have he : sin d * arc r K h b c x = b*sin (d-s)+arc r K h b c R*sin s := by
    rw [sin_sub]
    unfold arc d s
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hb (sin_nonneg_of_nonneg_of_le_pi
    (sub_nonneg.mpr hsd) (by linarith))) (mul_pos hy hsπ)

variable (hK : 0 < K) (hh : 0 < h)

theorem propagate_pos (hr : 0 ≤ r) (hrR : r < R) (hu : 0 < u)
    (hd : K*(R-r)/h ≤ 2.81) (hy : 0 < stepU r R K h u v)
    {x : ℝ} (hx : x ∈ Icc r R) (hp : 0 < x) :
    0 < (propagate r u v hK hh).u x := by
  rcases hx.1.eq_or_lt with he | he
  · subst x
    rwa [(at_start hK hh hp u v).1]
  rw [← (at_end hK hh hr hrR u v).1] at hy
  exact div_pos (arc_positive hK hh (mul_nonneg hr hu.le) hd
    ((div_pos_iff_of_pos_right (hr.trans_lt hrR)).mp hy) ⟨he,hx.2⟩) hp

theorem start_bounds (hl : 0 ≤ l) (ha : 0 < a) (hla : l ≤ a)
    (hd : K*(a-l)/h ≤ 2.81) :
    (propagate l 1 0 hK hh).u a ∈ Icc (cos (K*(a-l)/h)) 1 ∧
    (propagate l 1 0 hK hh).v a ≤ 0 := by
  rcases hla.eq_or_lt with he | he
  · subst l
    rw [(at_start hK hh ha 1 0).1,(at_start hK hh ha 1 0).2]
    simp
  rw [(at_end hK hh hl he 1 0).1,(at_end hK hh hl he 1 0).2]
  let d := K*(a-l)/h
  have hp : 0 < d := div_pos (mul_pos hK (sub_pos.mpr he)) hh
  have hπ : d ≤ π := hd.trans (by linarith [pi_gt_three])
  have hs := sin_nonneg_of_nonneg_of_le_pi hp.le hπ
  have ht : cos d ≤ sin d/d := (le_div_iff₀ hp).mpr (by linarith [sin_tangent ⟨hp.le,hπ⟩])
  have hu : sin d/d ≤ 1 := (div_le_one hp).mpr (sin_le hp.le)
  have hg := div_nonneg hl ha.le
  have hj := sub_nonneg.mpr ((div_le_one ha).mpr he.le)
  simp only [stepU,stepV,mul_one,mul_zero,add_zero]
  rw [show K*(a-l)/h = d from rfl]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ht hj]
  · linarith only [mul_le_mul_of_nonneg_left hu hj,mul_le_mul_of_nonneg_left (cos_le_one d) hg]
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by simpa using neg_nonpos.mpr hg) hs)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le))

theorem start_offset (hl : 0 ≤ l) (ha : 0 < a) (hla : l ≤ a)
    (hd : K*(a-l)/h ≤ 2.81) (hu : 0 < (propagate l 1 0 hK hh).u a) :
    -(1/h) ≤ a*((companion l hK hh).u a/(propagate l 1 0 hK hh).u a) := by
  have h₀ := (start_bounds hK hh hl ha hla hd).1.1
  rw [(companion_end hK hh ha l).1,startZ]
  field_simp
  linarith

end HawkingRadiation.Uniform.ColdWall.Slab
