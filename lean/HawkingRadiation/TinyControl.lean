import HawkingRadiation.TinyWall
import HawkingRadiation.WallDisk

/-!
# Propagation across the inner dyads at bounded frequencies

A one-step estimate on the velocity square pays for changes of the
field. Summing the estimate avoids any exchange of singular double
integrals. The argument applies to real waves and to normalized positive
imaginary-frequency solutions with a reflecting left endpoint.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

theorem dyad_double (j : ℕ) : 2*dyad (j+1) = dyad j := by
  rw [dyad_start,start_half]; ring

theorem innerSquares_step (g : ℝ → ℝ) {d j : ℕ} (hj : d ≤ j) :
    innerSquares g d (j+1) = innerSquares g d j + Transfer.length g (start (j+1))^2 :=
  Finset.sum_Ioc_succ_top hj _

theorem innerSquares_nonneg (g : ℝ → ℝ) (d j : ℕ) : 0 ≤ innerSquares g d j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace Transfer

variable {g u v f : ℝ → ℝ} {a b x t K C : ℝ} {d J : ℕ}

private theorem increasing {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ r ∈ Ioo a b, ∃ d, HasDerivAt f d r ∧ 0 ≤ d) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
  · rw [interior_Icc]
    exact fun r hr => (hd r hr).choose_spec.1.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    obtain ⟨_,h,h'⟩ := hd r hr
    rwa [h.deriv]

private theorem shell_variation (hg : Speed g t) (ha : t < a) (hc : 0 ≤ C)
    (hf : ContinuousOn f (Icc (2*a) (4*a)))
    (hd : ∀ r ∈ Ioo (2*a) (4*a), ∃ d, HasDerivAt f d r ∧ |d| ≤ C/g r)
    (hx : x ∈ Icc (2*a) (4*a)) : |f x - f (2*a)| ≤ C * length g a := by
  have ha₀ := hg.radius_pos ha
  have hl := hg.optical_cont ha
  have hd' (r : ℝ) (hr : r ∈ Ioo (2*a) (4*a)) := hg.optical_deriv ha
    (show a ≤ r by linarith [hr.1])
  have hm : MonotoneOn (fun r => C*optical g a r - f r) (Icc (2*a) (4*a)) := by
    apply increasing ((continuous_const.mul hl).continuousOn.sub hf)
    intro r hr
    obtain ⟨q,hq,hq'⟩ := hd r hr
    refine ⟨_,((hd' r hr).const_mul C).fun_sub hq,?_⟩
    rw [← mul_div_assoc,mul_one]
    exact sub_nonneg.mpr (le_abs_self q |>.trans hq')
  have hp : MonotoneOn (fun r => C*optical g a r + f r) (Icc (2*a) (4*a)) := by
    apply increasing ((continuous_const.mul hl).continuousOn.add hf)
    intro r hr
    obtain ⟨q,hq,hq'⟩ := hd r hr
    refine ⟨_,((hd' r hr).const_mul C).fun_add hq,?_⟩
    rw [← mul_div_assoc,mul_one]
    linarith only [(abs_le.mp hq').1]
  have hi := left_mem_Icc.mpr (hx.1.trans hx.2)
  have h₁ := hm hi hx hx.1
  have h₂ := hp hi hx hx.1
  have h₃ := mul_le_mul_of_nonneg_left (hg.optical_mono ha
    (show a ≤ x by linarith [hx.1]) (show a ≤ 4*a by linarith) hx.2) hc
  rw [hg.length_eq ha]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Only absolute derivative bounds are needed. The derivatives may be
specified on the open interval, allowing a boundary-normalized mode. -/
structure InnerPair (g : ℝ → ℝ) (K a b : ℝ) (u v : ℝ → ℝ) : Prop where
  field : ContinuousOn u (Icc a b)
  flux : ContinuousOn (fun r => r^2*v r) (Icc a b)
  du : ∀ r ∈ Ioo a b, ∃ d, HasDerivAt u d r ∧ |d| ≤ K*|v r|/g r
  dv : ∀ r ∈ Ioo a b, ∃ d, HasDerivAt (fun y => y^2*v y) d r ∧ |d| ≤ K*r^2/g r

namespace InnerPair

theorem mono (h : InnerPair g K a b u v) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    InnerPair g K a' b' u v :=
  ⟨h.field.mono (Icc_subset_Icc ha hb),h.flux.mono (Icc_subset_Icc ha hb),
    fun _ hr => h.du _ (Ioo_subset_Ioo ha hb hr),fun _ hr => h.dv _ (Ioo_subset_Ioo ha hb hr)⟩

private theorem shell_flux (h : InnerPair g K (2*a) (4*a) u v) (hg : Speed g t)
    (ha : t < a) (hk : 0 ≤ K) (hx : x ∈ Icc (2*a) (4*a)) :
    x^2 * |v x| ≤ (2*a)^2 * |v (2*a)| + K*(4*a)^2*length g a := by
  have ha₀ := hg.radius_pos ha
  have hd (r : ℝ) (hr : r ∈ Ioo (2*a) (4*a)) :
      ∃ d, HasDerivAt (fun y => y^2*v y) d r ∧ |d| ≤ K*(4*a)^2/g r := by
    obtain ⟨_,hd,he⟩ := h.dv r hr
    refine ⟨_,hd,he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hr.1]) hr.2.le 2) hk)
      (hg.pos (by linarith [hr.1])).le)⟩
  have hh := shell_variation hg ha (by positivity) h.flux hd hx
  have hh' := abs_sub_abs_le_abs_sub (x^2*v x) ((2*a)^2*v (2*a))
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg (2*a))] at hh'
  linarith only [hh,hh']

private theorem shell_cost (h : InnerPair g K (2*a) (4*a) u v) (hg : Speed g t)
    (ha : t < a) (hk : 0 ≤ K) (hx : x ∈ Icc (2*a) (4*a)) :
    |u x - u (2*a)| + v (4*a)^2 ≤ v (2*a)^2 + 8*K^2*length g a^2 := by
  have ha₀ := hg.radius_pos ha
  have hl : 0 ≤ length g a := by
    rw [hg.length_eq ha]
    exact sub_nonneg.mpr (hg.optical_mono ha (by show a ≤ 2*a; linarith)
      (by show a ≤ 4*a; linarith) (by linarith))
  have hv (r : ℝ) (hr : r ∈ Icc (2*a) (4*a)) :
      |v r| ≤ |v (2*a)| + 4*K*length g a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*a)^2)
    have h₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr.1 2)
      (abs_nonneg (v r))
    linarith only [h₀,h.shell_flux hg ha hk hr]
  have hd (r : ℝ) (hr : r ∈ Ioo (2*a) (4*a)) :
      ∃ d, HasDerivAt u d r ∧ |d| ≤ K*(|v (2*a)| + 4*K*length g a)/g r := by
    obtain ⟨_,hd,he⟩ := h.du r hr
    exact ⟨_,hd,he.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hv r (Ioo_subset_Icc_self hr)) hk)
      (hg.pos (by linarith [hr.1])).le)⟩
  have h₁ := shell_variation hg ha (by positivity) h.field hd hx
  have h₂ : |v (4*a)| ≤ |v (2*a)|/4 + K*length g a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (4*a)^2)
    linarith only [h.shell_flux hg ha hk (right_mem_Icc.mpr (hx.1.trans hx.2))]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃
  have h₄ := sq_nonneg (|v (2*a)|-K*length g a)
  have h₅ := sq_abs (v (2*a))
  nlinarith only [h₁,h₃,h₄,h₅,sq_nonneg (K*length g a),sq_nonneg (v (2*a))]



theorem flux_control (h : InnerPair g K (dyad J) (dyad d) u v) (hg : Speed g t)
    (ha : t < start J) (hk : 0 ≤ K) (hj : d ≤ J) :
    v (dyad d)^2 ≤ v (dyad J)^2 + 8*K^2*innerSquares g d J := by
  induction J, hj using Nat.le_induction with
  | base =>
    simp [innerSquares]
  | succ j hj ih =>
    have h₀ := dyad_anti (Nat.le_succ j)
    have h₁ := dyad_anti hj
    have hh := h.mono (a' := dyad (j+1)) le_rfl h₁
    have hd : 2*start (j+1) = dyad (j+1) := dyad_double _
    have hd' : 4*start (j+1) = dyad j := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc,hd,dyad_double]
    rw [← hd,← hd'] at hh
    have hu (z : ℝ) (hz : z ∈ Icc (dyad (j+1)) (dyad j)) :
        |u z - u (dyad (j+1))| + v (dyad j)^2 ≤
          v (dyad (j+1))^2 + 8*K^2*Transfer.length g (start (j+1))^2 := by
      simpa only [hd,hd'] using hh.shell_cost hg ha hk (x := z) (by rwa [hd,hd'])
    rw [innerSquares_step g hj]
    have hi := ih (h.mono h₀ le_rfl) (ha.trans_le (dyad_anti (Nat.le_succ _)))
    linarith only [hi, hu _ (right_mem_Icc.mpr h₀), abs_nonneg (u (dyad j) - u (dyad (j+1)))]

theorem field_change (h : InnerPair g K (dyad J) (dyad d) u v) (hg : Speed g t)
    (ha : t < start J) (hk : 0 ≤ K) (hj : d ≤ J) (hx : x ∈ Icc (dyad J) (dyad d)) :
    |u x - u (dyad J)| ≤ v (dyad J)^2 + 8*K^2*innerSquares g d J := by
  induction J, hj using Nat.le_induction with
  | base =>
    have he := le_antisymm hx.2 hx.1
    simp [he,innerSquares,sq_nonneg]
  | succ j hj ih =>
    have h₀ := dyad_anti (Nat.le_succ j)
    have h₁ := dyad_anti hj
    have hh := h.mono (a' := dyad (j+1)) le_rfl h₁
    have hd : 2*start (j+1) = dyad (j+1) := dyad_double _
    have hd' : 4*start (j+1) = dyad j := by
      rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc,hd,dyad_double]
    rw [← hd,← hd'] at hh
    have hu (z : ℝ) (hz : z ∈ Icc (dyad (j+1)) (dyad j)) :
        |u z - u (dyad (j+1))| + v (dyad j)^2 ≤
          v (dyad (j+1))^2 + 8*K^2*Transfer.length g (start (j+1))^2 := by
      simpa only [hd,hd'] using hh.shell_cost hg ha hk (x := z) (by rwa [hd,hd'])
    rw [innerSquares_step g hj]
    rcases le_total x (dyad j) with hl | hr
    · linarith only [hu x ⟨hx.1,hl⟩,sq_nonneg (v (dyad j)),
        mul_nonneg (sq_nonneg K) (innerSquares_nonneg g d j)]
    have hi := ih (h.mono h₀ le_rfl) (ha.trans_le (dyad_anti (Nat.le_succ _))) ⟨hr,hx.2⟩
    linarith only [hi, hu _ (right_mem_Icc.mpr h₀),
      abs_sub_le (u x) (u (dyad j)) (u (dyad (j+1)))]

end InnerPair

variable {k : ℝ} {w : Wave g k (Ioi t)}

theorem Reflecting.innerPair (hw : Reflecting w a) (hg : Speed g t) (ha : t < a)
    (hk : 0 < k) (hle : k ≤ K) (b : ℝ) : InnerPair g K a b w.u w.v := by
  refine ⟨fun _ hr => (w.du (ha.trans_le hr.1)).continuousAt.continuousWithinAt,
    fun _ hr => (w.dflux (ha.trans_le hr.1)).continuousAt.continuousWithinAt,?_,?_⟩
  · intro r hr
    refine ⟨_,w.du (ha.trans hr.1),?_⟩
    have hp := hg.pos (ha.trans hr.1)
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos hk]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) hp.le
  intro r hr
  refine ⟨_,w.dflux (ha.trans hr.1),?_⟩
  have hp := hg.pos (ha.trans hr.1)
  have hu : |w.u r| ≤ 1 := by
    exact abs_le.mpr ⟨by nlinarith [hw.field_le_one hg ha hr.1.le, sq_nonneg (w.v r)],
      by nlinarith [hw.field_le_one hg ha hr.1.le, sq_nonneg (w.v r)]⟩
  rw [abs_div,abs_of_pos hp,abs_neg,abs_mul,abs_mul,abs_of_pos hk,abs_of_nonneg (sq_nonneg _)]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hu).trans
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _))) hp.le

theorem Reflecting.tiny_field (hw : Reflecting w (dyad J)) (hg : Speed g t)
    (ha : t < start J) (hk : 0 < k) (hle : k ≤ K) (hj : d ≤ J)
    (hx : x ∈ Icc (dyad J) (dyad d)) :
    |w.u x - 1| ≤ 8*K^2*innerSquares g d J := by
  have h := (hw.innerPair hg (ha.trans_le (dyad_anti (Nat.le_succ _))) hk hle _
    ).field_change hg ha (hk.le.trans hle) hj hx
  simpa only [hw.1,hw.2,zero_pow (by decide : 2 ≠ 0),zero_add] using h

end Transfer
end HawkingRadiation
