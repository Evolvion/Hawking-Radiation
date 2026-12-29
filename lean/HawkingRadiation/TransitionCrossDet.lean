import HawkingRadiation.TransitionPower

/-! # Wave determinants in a continuous family of exteriors

Matching at a common horizon-unit radius keeps the radial interval fixed.
On each compact subinterval the optical coefficients converge uniformly.
The two ends can be treated separately using the flux bounds.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

/-- Continuity of the horizon scale and of the exterior speed away from
the horizon. No uniformity at the horizon or infinity is assumed. -/
structure ContinuousFamily (e : ℝ → Exterior) (s : Set ℝ) : Prop where
  scale : ContinuousOn (fun u => horizonScale (e u)) s
  speed : ContinuousOn (fun p : ℝ × ℝ => (e p.1).g p.2) (s ×ˢ Ioi 1)

namespace Cross

variable {u v : Exterior} {k r : ℝ}

def density (u : Exterior) (r : ℝ) := horizonScale u / u.g r

abbrev Wave (u : Exterior) (k : ℝ) :=
  Solution (thermal u (horizonScale u)) k (Ioi (horizonScale u))

def left (P : Wave u k) (r : ℝ) := leftWave P (horizonScale u * r)
def right (P : Wave u k) (r : ℝ) := rightWave P (horizonScale u * r)

theorem left_deriv (P : Wave u k) (hr : 1 < r) :
    HasDerivAt (left P)
      (right P r/r - Complex.I*k*(density u r : ℂ)*left P r) r := by
  have hp := horizonScale_pos u
  refine ((leftWave_deriv P hp.le (lt_mul_of_one_lt_right hp hr)).scomp r
    ((hasDerivAt_id' r).const_mul (horizonScale u))).congr_deriv ?_
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Complex.real_smul,thermal,mul_div_cancel_left₀ _ hp.ne',density,right,left]
  push_cast
  field_simp

theorem right_deriv (P : Wave u k) (hr : 1 < r) :
    HasDerivAt (right P)
      (left P r/r + Complex.I*k*(density u r : ℂ)*right P r) r := by
  have hp := horizonScale_pos u
  refine ((rightWave_deriv P hp.le (lt_mul_of_one_lt_right hp hr)).scomp r
    ((hasDerivAt_id' r).const_mul (horizonScale u))).congr_deriv ?_
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [Complex.real_smul,thermal,mul_div_cancel_left₀ _ hp.ne',density,left,right]
  push_cast
  field_simp

def cross (P : Wave u k) (Y : Wave v k) (r : ℝ) :=
  right P r*left Y r - right Y r*left P r

def rate (P : Wave u k) (Y : Wave v k) (r : ℝ) :=
  Complex.I*k*((density u r - density v r : ℝ) : ℂ) *
    (right P r*left Y r + right Y r*left P r)

theorem cross_deriv (P : Wave u k) (Y : Wave v k) (hr : 1 < r) :
    HasDerivAt (cross P Y) (rate P Y r) r := by
  refine (((right_deriv P hr).fun_mul (left_deriv Y hr)).fun_sub
    ((right_deriv Y hr).fun_mul (left_deriv P hr))).congr_deriv ?_
  unfold rate
  push_cast
  ring

def bounded (P : Wave u k) (x B : ℝ) :=
  ‖left P x‖ ≤ B ∧ ‖right P x‖ ≤ B

theorem cross_change (P : Wave u k) (Y : Wave v k) (hk : 0 < k)
    {a B : ℝ} (ha : 1 < a) (hr : 1 < r) (hb : 0 ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ x ∈ uIcc a r, |density u x - density v x| ≤ δ)
    (hP : ∀ x ∈ uIcc a r, bounded P x B) (hY : ∀ x ∈ uIcc a r, bounded Y x B) :
    ‖cross P Y r - cross P Y a‖ ≤
      k*δ*(B*B+B*B)*‖r-a‖ := by
  have hx {x : ℝ} (h : x ∈ uIcc a r) : 1 < x := (lt_min ha hr).trans_le h.1
  have hd : ∀ x ∈ uIcc a r, HasDerivWithinAt (cross P Y) (rate P Y x) (uIcc a r) x :=
    fun x hh => (cross_deriv P Y (hx hh)).hasDerivWithinAt
  have he (x : ℝ) (hh : x ∈ uIcc a r) :
      ‖rate P Y x‖ ≤ k*δ*(B*B+B*B) := by
    rw [rate,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg hk.le,Complex.norm_real,Real.norm_eq_abs]
    obtain ⟨hl,hr'⟩ := hP x hh
    obtain ⟨hl',hr''⟩ := hY x hh
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hdiff x hh) hk.le)
      ?_ (norm_nonneg _) (by positivity)
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hr' hl' (norm_nonneg _) hb)
      (mul_le_mul hr'' hl (norm_nonneg _) hb)
  exact (convex_Icc (min a r) (max a r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (left_mem_uIcc (a:=a) (b:=r)) right_mem_uIcc

variable {e : ℝ → Exterior} {s : Set ℝ} {τ : ℝ}

theorem density_close (he : ContinuousFamily e s) (ht : τ ∈ s)
    {a δ : ℝ} (ha : 1 < a) (hr : 1 < r) (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝[s] τ, ∀ x ∈ uIcc a r, |density (e u) x - density (e τ) x| ≤ δ := by
  have hc : ContinuousOn (fun u x => density (e u) x).uncurry (s ×ˢ uIcc a r) := by
    have hs : s ×ˢ uIcc a r ⊆ s ×ˢ Ioi 1 :=
      fun _ h => ⟨h.1,(lt_min ha hr).trans_le h.2.1⟩
    exact (he.scale.comp continuousOn_fst (fun _ h => h.1)).div (he.speed.mono hs)
      (fun p h => ((e p.1).speed_bounds (hs h).2).1.ne')
  obtain ⟨w,hw,h⟩ := isCompact_uIcc.mem_uniformity_of_prod hc ht
    (Metric.dist_mem_uniformity hδ)
  filter_upwards [hw] with z hz x hx
  simpa only [Real.dist_eq] using (show dist (density (e z) x) (density (e τ) x) < δ from
    h z hz x hx).le

/-- A uniformly small determinant at either endpoint gives convergence
at each fixed interior radius. -/
theorem cross_zero (he : ContinuousFamily e s) (P : (u : ℝ) → Wave (e u) k) (ht : τ ∈ s)
    (hk : 0 < k) (hr : 1 < r)
    (hend : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 1 < a ∧ ∃ B : ℝ, 0 ≤ B ∧
       ∀ᶠ u in 𝓝[s] τ, (∀ x ∈ uIcc a r, bounded (P u) x B) ∧
          ‖cross (P u) (P τ) a‖ < ε) :
    Tendsto (fun u => cross (P u) (P τ) r) (𝓝[s] τ) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  obtain ⟨a,ha,B,hb,hu⟩ := hend (ε/2) (half_pos hp)
  have hc : Tendsto (fun δ => k*δ*(B*B+B*B)*‖r-a‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using!
      ((hh.const_mul k).mul_const (B*B+B*B)).mul_const ‖r-a‖
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hl⟩ := (hpos.and (hc.eventually_lt_const (half_pos hp))).exists
  have hτ := (mem_of_mem_nhdsWithin ht hu).1
  filter_upwards [hu,density_close he ht ha hr hδ] with z hz hd
  have hchange := cross_change (P z) (P τ) hk ha hr hb hδ.le hd hz.1 hτ
  rw [dist_zero_right]
  linarith only [norm_sub_norm_le (cross (P z) (P τ) r) (cross (P z) (P τ) a),hchange,hz.2,hl]

end Cross
end HawkingRadiation.Response
