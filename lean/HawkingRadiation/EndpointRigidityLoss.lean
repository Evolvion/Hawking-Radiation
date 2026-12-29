import HawkingRadiation.EndpointRigidityWindow

/-! # Separating the lapse deficit in the retained wave loss

Multiplying the density by A(R(s))/A(d) leaves the sharp comparison
intact. The remainder controls a phase window in a shrinking radial
interval, independently of its optical length.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Throat

open Transfer Optical

section Single

variable {e : Exterior} {t d ε k : ℝ} {R : ℝ → ℝ}

def base (e : Exterior) (t d : ℝ) (R : ℝ → ℝ) (ε k s : ℝ) :=
  max (1-cos (2*k*s)-ε) 0 * e.density t d (R s)

theorem base_bounds (hr : ∀ s ≥ 0, e.Inward t d s R) {s : ℝ} (hs : 0 ≤ s) :
    base e t d R ε k s ∈ Icc 0 (retained e t R ε k s) := by
  have h := hr s hs
  have hp := e.density_bounds h.positive (h.region s (right_mem_Icc.mpr hs))
  exact ⟨mul_nonneg (le_max_right _ _) hp.1.le, mul_le_mul_of_nonneg_left hp.2 (le_max_right _ _)⟩

theorem base_integrable (hr : ∀ s ≥ 0, e.Inward t d s R)
    (hi : IntegrableOn (retained e t R ε k) (Ioi 0)) :
    IntegrableOn (base e t d R ε k) (Ioi 0) := by
  have hc : ContinuousOn R (Ioi 0) := by
    intro s hs
    have hu : 0 < s := hs
    exact ((hr (s+1) (by linarith)).cont.continuousAt
      (Icc_mem_nhds hu (by linarith))).continuousWithinAt
  have hm : MapsTo R (Ioi 0) (Ici 1) := fun s hs =>
    ((hr s (le_of_lt hs)).region s (right_mem_Icc.mpr (le_of_lt hs))).1.le
  have hv : ContinuousOn e.potential (Ici 1) := e.cA.mul (e.cA.mul e.cf)
  have hc' : ContinuousOn (base e t d R ε k) (Ioi 0) := by
    unfold base Exterior.density
    exact ContinuousOn.mul (by fun_prop) ((hv.comp hc hm).div_const _)
  apply hi.integrable.mono' (hc'.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := base_bounds (ε := ε) (k := k) hr (le_of_lt hs)
  rw [norm_of_nonneg h.1]
  exact h.2

private theorem surplus_at (ht : 0 < t) (hd : 1+t ≤ d) {r : ℝ}
    (hr : r ∈ Icc (1+t/2) (1+t)) (hinv : R (e.flight t d r) = r) :
    gap e t d / t * (2*sin (k*e.flight t d r)^2 - ε) ≤
    (retained e t R ε k (e.flight t d r) - base e t d R ε k (e.flight t d r)) *
      (t / e.g r) := by
  have hx : 1 < 1+t/2 := by linarith
  have hy : 1 < 1+t := by linarith
  have hr' := hx.trans_le hr.1
  have hd' := hy.trans_le hd
  have hg := (e.speed_bounds hr').1
  have ha := e.A_pos hd'.le
  have h₁ := e.lapse_mono (mem_Ici.mpr hr'.le) (mem_Ici.mpr hy.le) hr.2
  have h₂ := e.lapse_mono (mem_Ici.mpr hy.le) (mem_Ici.mpr hd'.le) hd
  have hu : gap e t d ≤ 1 - e.A r / e.A d := by
    rw [gap,max_eq_left (sub_nonneg.mpr h₂),le_sub_comm,div_le_iff₀ ha]
    linarith only [h₁,mul_le_of_le_one_left (sub_nonneg.mpr h₂) (e.lapse_le_one hd'.le)]
  let p := max (1-cos (2*k*e.flight t d r)-ε) 0
  have hp : 2*sin (k*e.flight t d r)^2 - ε ≤ p := by
    rw [sin_sq_eq_half_sub,← mul_assoc]
    exact (le_of_eq (by ring)).trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left hp (div_nonneg (gap_mem e ht hd').1 ht.le)).trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu ht.le)
    (show 0 ≤ p from le_max_right _ _)).trans_eq ?_
  unfold retained base Exterior.density Exterior.potential p
  rw [hinv]
  field_simp

theorem retained_split (hr : ∀ s ≥ 0, e.Inward t d s R)
    (hinv : ∀ r, 1 < r → R (e.flight t d r) = r)
    (hd : 1+t ≤ d) (he : 0 ≤ ε) (hi : IntegrableOn (retained e t R ε k) (Ioi 0)) :
    (∫ s in Ioi 0, base e t d R ε k s) + 2 * penalty e t d k - ε ≤
      ∫ s in Ioi 0, retained e t R ε k s := by
  have ht := (hr 0 le_rfl).positive
  let x := 1+t/2
  let y := 1+t
  have hx : 1 < x := by unfold x; linarith
  have hxy : x ≤ y := by unfold x y; linarith
  have hy := hx.trans_le hxy
  have hd' := hy.trans_le hd
  let s := e.flight t d
  let L := fun u => retained e t R ε k u - base e t d R ε k u
  have hL : IntegrableOn L (Ioi 0) := hi.integrable.sub (base_integrable hr hi).integrable
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact sub_nonneg.mpr (base_bounds hr (le_of_lt hu)).2
  have h₀ : 0 ≤ s y := e.flight_nonneg ht hy hd
  have hs : s y ≤ s x := (e.flight_strictAnti ht hd').antitoneOn hx hy hxy
  have hI : Ioc (s y) (s x) ⊆ Ioi 0 := fun _ h => h₀.trans_lt h.1
  have hm : (∫ u in s y..s x, L u) ≤ ∫ u in Ioi 0, L u := by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_mono_set hL hn (Eventually.of_forall fun _ h => hI h)
  have hr' (r : ℝ) (hu : r ∈ Icc x y) : 1 < r := hx.trans_le hu.1
  have hc : ContinuousOn (fun r => -(t/e.g r)) (uIcc x y) := by
    rw [uIcc_of_le hxy]
    have hg : ContinuousOn e.g (Ici 1) := e.cA.mul e.cf
    exact (continuousOn_const.div (hg.mono (fun _ hu => (hr' _ hu).le))
      (fun r hu => (e.speed_bounds (hr' r hu)).1.ne')).neg
  have hj : ContinuousOn L (s '' uIcc x y) := by
    have hcR := (hr (s x) (h₀.trans hs)).cont
    have hmR := (hr (s x) (h₀.trans hs)).region
    have hreg : MapsTo R (Icc 0 (s x)) (Ici 1) := fun u hu => (hmR u hu).1.le
    have hcP : ContinuousOn e.potential (Ici 1) := e.cA.mul (e.cA.mul e.cf)
    have hcB : ContinuousOn (base e t d R ε k) (Icc 0 (s x)) := by
      unfold base Exterior.density
      exact ContinuousOn.mul (by fun_prop) ((hcP.comp hcR hreg).div_const _)
    apply (((hr (s x) (h₀.trans hs)).retained_continuous ε k).sub hcB).mono
    rw [uIcc_of_le hxy]
    rintro _ ⟨r,h,rfl⟩
    exact ⟨e.flight_nonneg ht (hr' r h) (h.2.trans hd),
      (e.flight_strictAnti ht hd').antitoneOn hx (hr' r h) h.1⟩
  have hD (r : ℝ) (hu : r ∈ uIcc x y) : HasDerivAt s (-(t/e.g r)) r :=
    e.dflight hd' (hr' _ (by rwa [uIcc_of_le hxy] at hu))
  have hsub := intervalIntegral.integral_comp_mul_deriv' hD hc hj
  rw [intervalIntegral.integral_symm,← hsub,← intervalIntegral.integral_neg] at hm
  let p := fun r => sin (k*s r)^2
  have hp : ContinuousOn p (Icc x y) := by
    have hc' : ContinuousOn s (Icc x y) := (e.flight_continuous t hd').mono hr'
    unfold p
    fun_prop
  have hbound : (∫ r in x..y, gap e t d / t * (2*p r - ε)) ≤ ∫ u in Ioi 0, L u := by
    refine le_trans (intervalIntegral.integral_mono_on hxy ?_ ?_ ?_) hm
    · exact (ContinuousOn.mul continuousOn_const
        ((continuousOn_const.mul hp).sub continuousOn_const)).intervalIntegrable_of_Icc hxy
    · exact ((hj.comp (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
        (mapsTo_image _ _)).mul hc).neg.intervalIntegrable
    · intro r h
      rw [mul_neg,neg_neg]
      exact surplus_at ht hd h (hinv r (hr' r h))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun r => 2*p r) (g := fun _ => ε)
      ((continuousOn_const.mul hp).intervalIntegrable_of_Icc hxy)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hbound
  unfold L at hbound
  rw [integral_sub hi (base_integrable hr hi)] at hbound
  have hx' : y-x = t/2 := by unfold x y; ring
  rw [hx', mul_sub, show gap e t d / t * (t/2 * ε) = gap e t d*ε/2 by field_simp] at hbound
  rw [penalty,window_eq _ _ _ _ hxy]
  change _ + 2*(gap e t d/t * ∫ r in x..y, p r) - ε ≤ _
  linarith only [hbound, mul_le_of_le_one_left he (gap_mem e ht hd').2,he]

end Single

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {A k : ℝ}

/-- The sharp density estimate holds already after removing the
fraction of the lapse above the orbit radius. -/
theorem Match.base_density (h : Match e t d R A) (ha : 0 < A) {s : ℝ} (hs : 0 < s) :
    Lower (fun n => (e n).density (t n) (d n) (R n s)) (W s / A) := by
  let a := fun n => d n ^ 6 * (e n).A (d n)
  let z := fun n => ratio (4*π) (a n) ((e n).g (d n) / t n ^ 2) * exp (-(4*π*d n^2*s))
  have hu : Tendsto a atTop (𝓝 A) := by simpa [a] using (h.radius.pow 6).mul h.lapse
  have hz : Tendsto z atTop (𝓝 (exp (-(4*π*s)))) := by
    simpa [z,a] using h.ratio_limit.mul
      (Real.continuous_exp.continuousAt.tendsto.comp (((h.radius.pow 2).const_mul (4*π)).mul_const s).neg)
  have hd : 0 < 1 - exp (-(4*π*s)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have ht : Tendsto (fun n => profile (4*π) (a n) (z n)) atTop (𝓝 (W s / A)) := by
    rw [← profile_eq hs]
    exact ((tendsto_const_nhds (x := (4*π)^2)).div hu ha.ne').mul
      (hz.div ((hz.const_sub 1).pow 2) (pow_ne_zero _ hd.ne'))
  exact (Lower.of_tendsto ht).mono (Eventually.of_forall fun n =>
    (h.orbit n s hs.le).density_lower hs.le (by positivity) (h.scale n))

theorem Match.base_floor (h : Match e t d R A) (hA : 0 < A) (hk : 0 < k)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hi : ∀ n, IntegrableOn (retained (e n) (t n) (R n) (ε n) k) (Ioi 0)) :
    Lower (fun n => (∫ s in Ioi 0, base (e n) (t n) (d n) (R n) (ε n) k s) *
      (2 / d n^3)) (loss k / A) := by
  let f (s : ℝ) := (1-cos (2*k*s))*W s/A
  let F n := base (e n) (t n) (d n) (R n) (ε n) k
  have hf : IntegrableOn f (Ioi 0) := (integrable_kernel hk).div_const _
  have hp (n : ℕ) : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] F n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (base_bounds (h.orbit n) (le_of_lt hs)).1
  have hl : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Lower (fun n => F n s) (f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rcases (sub_nonneg.mpr (cos_le_one (2*k*s))).eq_or_lt with hz | hz
    · have hzero : f s = 0 := by unfold f; rw [← hz, zero_mul, zero_div]
      rw [hzero]
      exact Lower.constant (Eventually.of_forall fun n =>
        (base_bounds (h.orbit n) (le_of_lt hs)).1)
    · have hfac := (he.const_sub (1 - cos (2*k*s))).max (tendsto_const_nhds (x := (0:ℝ)))
      rw [sub_zero, max_eq_left hz.le] at hfac
      have hh := (h.base_density hA hs).mul_tendsto hfac hz
      simpa only [F,base,f,mul_div_assoc,mul_comm (max _ _),mul_comm (1-cos (2*k*s))] using hh
  have hg := Lower.integral hf (fun n => base_integrable (h.orbit n) (hi n)) hp hl
  have ht : Tendsto (fun n => 2 / d n^3) atTop (𝓝 2) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2:ℝ))).div (h.radius.pow 3) (by norm_num)
  rw [show loss k / A = (∫ s in Ioi 0, f s) * 2 by
    unfold f loss; rw [integral_div]; ring]
  exact hg.mul_tendsto ht (by norm_num)

theorem Match.incoming_surplus (h : Match e t d R A) (hf : Flight e t d ρ)
    (Q : ∀ n, Solution (thermal (e n) (t n)) k (Ioi (t n)))
    (hi : ∀ n, Incoming (Q n)) (hk : 0 < k) (hA : 0 < A) :
    Lower (fun n => (1 - Complex.normSq ((Q n).field (t n*ρ n)))/t n -
      2 * penalty (e n) (t n) (d n) k) (loss k/A) := by
  choose Y hY hinv _ _ using fun n =>
    (e n).exists_inward_inverse (h.orbit n 0 le_rfl).positive (h.d_gt n)
  have h' : Match e t d Y A := ⟨h.scale,hY,h.radius,h.lapse,h.speed⟩
  obtain ⟨z,X,hz,hs⟩ := hf.short
  let ε n := Transfer.error k (z n) (d n)
  have he : Tendsto ε atTop (𝓝 0) := by
    have hu := ((((hz.const_mul k).add ((h.radius.sub_const 1).const_mul 2)).const_mul 2).sqrt).const_mul 4
    simpa only [ε, Transfer.error,mul_zero,sub_self,add_zero,Real.sqrt_zero] using hu
  have hh (n : ℕ) := (hi n).retained_loss hk (hs n).1 (hs n).2.1 (hs n).2.2 (hY n)
  have hu := h'.base_floor hA hk he (fun n => (hh n).1)
  have hc : Tendsto (fun n => 2 / d n^3) atTop (𝓝 2) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2:ℝ))).div (h.radius.pow 3) (by norm_num)
  have hw := (he.mul hc).neg
  rw [zero_mul,neg_zero] at hw
  apply (hu.add_error hw).mono
  filter_upwards [h.window_inside,hc.eventually_const_lt (show (1:ℝ)<2 by norm_num)]
    with n hn hc'
  have ht := (h.orbit n 0 le_rfl).positive
  have he' : 0 ≤ ε n := by unfold ε Transfer.error; positivity
  have hb := retained_split (hY n) (hinv n) (show 1+t n ≤ d n by linarith) he' (hh n).1
  have hp := (penalty_mem (e n) ht (h.d_gt n) k).1
  linarith only [(hh n).2,mul_le_mul_of_nonneg_right hb (zero_le_one.trans hc'.le),
    mul_le_mul_of_nonneg_left hc'.le hp]

end HawkingRadiation.Throat
