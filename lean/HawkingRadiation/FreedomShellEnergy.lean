import HawkingRadiation.FreedomShellTransport

/-! # Far-field error and convergence of every fixed partial wave -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

open Angular HawkingRadiation.Uniform

namespace Tail

variable {e : Exterior} {Λ w B r R : ℝ}

def primitive (e : Exterior) (Λ w r : ℝ) := -((2+e.g r+|Λ|)/r)/w

lemma slope (hw : 0 < w) (hr : 1 < r) :
    ∃ d, HasDerivAt (primitive e Λ w) d r ∧
      |deriv e.g r/r+e.A r*Λ/r^2|/w ≤ d := by
  have hp := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  have ht : Transfer.Speed e.g 1 := by
    rw [show e.g = Transfer.thermal e 1 by funext s; simp [Transfer.thermal]]
    exact Transfer.thermal_speed e zero_lt_one
  have hu := (le_div_iff₀ hp).mp (ht.upper hr)
  have he : |deriv e.g r/r| ≤ (2+e.g r)/r^2-deriv e.g r/r := by
    rw [abs_div,abs_of_pos hp]
    field_simp
    rcases le_total 0 (deriv e.g r) with h|h
    · rw [abs_of_nonneg h]; linarith
    rw [abs_of_nonpos h]; linarith
  have hc : |e.A r*Λ/r^2| ≤ |Λ|/r^2 := by
    rw [abs_div,abs_mul,abs_of_pos (e.A_pos hr.le),abs_of_nonneg (sq_nonneg r)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg _) (e.lapse_le_one hr.le)) (sq_nonneg _)
  have hd := (e.dg hr).differentiableAt.hasDerivAt
  refine ⟨_,(((((hd.const_add 2).add_const |Λ|).fun_div (hasDerivAt_id' r) hp.ne').neg).div_const w),?_⟩
  apply div_le_div_of_nonneg_right _ hw.le
  refine (abs_add_le _ _).trans ((add_le_add he hc).trans_eq ?_)
  field_simp
  ring

lemma cross (X : Mode e Λ w) (r : ℝ) (hw : 0 < w) :
    |2*X.p r*X.y r| ≤ X.right r/w := by
  rw [le_div_iff₀ hw,show |2*X.p r*X.y r| * w = |2*X.p r*X.y r*w| by rw [abs_mul _ w,abs_of_pos hw],abs_le]
  unfold Mode.right
  constructor <;> nlinarith [sq_nonneg (X.p r+w*X.y r),sq_nonneg (X.p r-w*X.y r)]

lemma bound (z : Scattering e Λ w B) (hw : 0 < w) (hR : 1 < R) :
    |log (1+B) - log (1+(z.re.right R+z.im.right R))| ≤ (3+|Λ|)/R/w := by
  let F (r : ℝ) := log (1+(z.re.right r+z.im.right r))
  let G := primitive e Λ w
  have hd (r : ℝ) (hr : 1 < r) : ∃ f g, HasDerivAt F f r ∧ HasDerivAt G g r ∧ |f| ≤ g := by
    have hp : 0 < 1+(z.re.right r+z.im.right r) := by unfold Mode.right; positivity
    obtain ⟨g,hg,hb⟩ := slope (e := e) (Λ := Λ) hw hr
    refine ⟨_,_,(((z.re.right_deriv hr).fun_add (z.im.right_deriv hr)).const_add 1).log hp.ne',
      hg,le_trans ?_ hb⟩
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,← mul_add,abs_mul]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (cross z.re r hw) (cross z.im r hw))) (abs_nonneg _)).trans ?_
    rw [← add_div,← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)) hw.le
  have hm : MonotoneOn (fun s => F s+G s) (Ioi 1) := by
    apply Transfer.mono_of_deriv (convex_Ioi _)
    intro s hs
    obtain ⟨_,_,h₁,h₂,h₃⟩ := hd s hs
    exact ⟨_,h₁.fun_add h₂,by linarith [(abs_le.mp h₃).1]⟩
  have hn : AntitoneOn (fun s => F s-G s) (Ioi 1) := by
    apply Transfer.anti_of_deriv (convex_Ioi _)
    intro s hs
    obtain ⟨_,_,h₁,h₂,h₃⟩ := hd s hs
    exact ⟨_,h₁.fun_sub h₂,by linarith [(abs_le.mp h₃).2]⟩
  have hB := z.lower
  refine le_of_tendsto (((z.infinity.const_add 1).log
    (by linarith [sq_nonneg w])).sub_const (F R)).abs ?_
  filter_upwards [eventually_gt_atTop R] with r hr
  have hh : |F r-F R| ≤ G r-G R := by
    have hu := hm hR (hR.trans hr) hr.le
    have hv := hn hR (hR.trans hr) hr.le
    dsimp only at hu hv
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine hh.trans ?_
  have hp := (e.speed_bounds (hR.trans hr)).1
  have hR' := zero_lt_one.trans hR
  have hr' := hR'.trans hr
  have hzero : G r ≤ 0 := by
    unfold G primitive
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hw.le
  have hunit := (e.speed_bounds hR).2.1.trans (e.f_lt_one hR.le).le
  refine (show G r - G R ≤ 0-G R from by linarith only [hzero]).trans ?_
  unfold G primitive
  rw [zero_sub,← neg_div,neg_neg]
  gcongr
  linarith

end Tail

/-- A fixed interior survives, up to scale, out to radii escaping to infinity. -/
structure Escape (e : Exterior) (E : ℕ → Exterior) (R α : ℕ → ℝ) : Prop where
  inside : ∀ n, Inside e (E n) (R n) (α n)
  remote : Tendsto R atTop atTop
  normal : Tendsto α atTop (𝓝 1)

namespace Escape

variable {e : Exterior} {E : ℕ → Exterior} {α R : ℕ → ℝ}
  {w k : ℝ} (h : Escape e E R α)
include h

theorem energy_limit (Λ : ℝ) (hw : 0 < w) :
    Tendsto (fun n => energy (E n) Λ (α n*w)) atTop (𝓝 (energy e Λ w)) := by
  obtain ⟨z⟩ := scattering e Λ hw
  have ha := h.normal.mul_const w
  rw [one_mul] at ha
  have hb := ((tendsto_const_nhds (x := 3+|Λ|)).div_atTop h.remote).div ha hw.ne'
  rw [zero_div] at hb
  have he := ((h.normal.pow 2).mul (z.infinity.comp h.remote)).const_add 1
  rw [one_pow,one_mul] at he
  have hf := he.log (by linarith [z.lower,sq_nonneg w])
  have hg : Tendsto (fun n => log (1+energy (E n) Λ (α n*w))) atTop
      (𝓝 (log (1+energy e Λ w))) := by
    refine hf.congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ hb)
    intro n
    have u := h.inside n
    have hw' := mul_pos u.positive hw
    have hr : 1 < R n := by linarith [u.large]
    obtain ⟨q⟩ := scattering (E n) Λ hw'
    rw [dist_comm,Real.dist_eq]
    have ht := Tail.bound q hw' hr
    rw [u.match_energy z q hw ⟨hr,le_rfl⟩] at ht
    exact ht
  have ht := hg.rexp.sub_const 1
  rw [exp_log (by linarith [z.lower,sq_nonneg w]),add_sub_cancel_left] at ht
  refine ht.congr fun n => ?_
  obtain ⟨q⟩ := scattering (E n) Λ (mul_pos (h.inside n).positive hw)
  rw [exp_log (by linarith [q.lower,sq_nonneg (α n*w)]),add_sub_cancel_left]

theorem fixed_mode (l : ℕ) (hk : 0 < k) :
    Tendsto (fun n => D (spectrum (E n)) l (horizonScale (E n)*k))
      atTop (𝓝 (D (spectrum e) l (horizonScale e*k))) := by
  let w := horizonScale e*k
  have hw : 0 < w := mul_pos (horizonScale_pos e) hk
  have ha := h.normal.mul_const w
  rw [one_mul] at ha
  obtain ⟨z⟩ := scattering e (eigen l) hw
  have ht := (ha.pow 2).const_mul 4
  have he := (h.energy_limit (eigen l) hw).add ((ha.pow 2).const_mul 2)
  have hq := (ht.div he (by linarith [z.lower,sq_pos_of_pos hw])).div ht (by positivity)
  refine hq.congr fun n => ?_
  rw [(h.inside n).scale,mul_assoc]
  rfl

end Escape
end HawkingRadiation.Freedom
