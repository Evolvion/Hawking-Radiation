import HawkingRadiation.DensityCoreIntegral
import HawkingRadiation.DensityJacobian

/-! # The weighted density estimate

The initial cancellation is measured at each geometry's own outer
endpoint. In contrast, the integrated result starts at the larger of
the two optical times. The loss of the Jacobian on the second interval
is retained throughout.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e f : ℕ → Exterior} {t u v : ℕ → ℝ} {r R : ℕ → ℝ → ℝ} {ρ : ℝ}

/-- The necessary starting precision, expressed in the optical variable.
Only the positive part is relevant for a lower estimate. -/
def startError (e f : Exterior) (t u v : ℝ) :=
  max ((y e (101/100) - u - (y f (101/100) - v))/t) 0

def Matching (e f : ℕ → Exterior) (t u v : ℕ → ℝ) : Prop :=
  Tendsto (fun n => startError (e n) (f n) (t n) (u n) (v n) *
    (1-log (max (u n) (v n)))) atTop (𝓝 0)

/-- Data at the radial cutoff, at the optical switch and at the start.
The lapse convergence is only needed at each fixed positive multiple
of t. No rate or uniformity in this multiple is assumed. -/
structure Pair (e f : ℕ → Exterior) (t u v : ℕ → ℝ) (r R : ℕ → ℝ → ℝ)
    (M m : ℝ) : Prop where
  core : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n)
  ref : ∀ᶠ n in atTop, Core (f n) (t n) (v n) (R n)
  charge : ∀ᶠ n in atTop, Charged (f n)
  upper : 2 ≤ M
  lower : m ∈ Ioc 0 (1/2)
  startUpper : ∀ᶠ n in atTop, y (e n) (101/100) ≤ M*u n
  startLower : ∀ᶠ n in atTop, m*v n ≤ y (f n) (101/100)
  matching : Matching e f t u v
  lapse : ∀ ε ∈ Ioc (0:ℝ) 1, Tendsto (fun n => (e n).A (1+ε*t n)) atTop (𝓝 AStar)
  profile : ∃ Z : ℝ → ℝ, ContinuousOn Z (Ici 1) ∧ Tendsto Z atTop (𝓝 0) ∧
    (∀ s ≥ 1, Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s))) ∧
    (∀ s ≥ 1, Tendsto (fun n => (R n s-1)/t n) atTop (𝓝 (Z s)))

variable {M m a ε : ℝ}

private def lossFactor (a M m : ℝ) :=
  constant a m * (1 + 130 + 3*√M*(4/a^2)*(1+fee a + 3))

private theorem lossFactor_pos (ha : 0 < a) (hm : 0 < m) : 0 < lossFactor a M m := by
  have hh := constant_pos ha hm
  have hf := fee_pos ha
  unfold lossFactor
  positivity

private theorem combine {x y t δ B E s : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hm : 0 < m) (he : 0 < ε) (hE : 0 ≤ E)
    (hx : x ≤ constant a m*t^2 * (δ*(1-log s) + 2*(63*ε+2*ε) + 3*(√M*B)))
    (hδ : δ*(1-log s) ≤ ε) (hy : y ≤ ε)
    (hb : B ≤ 4/a^2 * (y + ε * (fee a + 3*E/t))) :
    x / t^2 ≤ lossFactor a M m * ε * (1+E/t) := by
  have hh := constant_pos ha hm
  have hu : B ≤ 4/a^2 * (ε + ε * (fee a + 3*E/t)) :=
    hb.trans (mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) (by positivity))
  have hv := (div_le_iff₀ (by positivity : 0 < t^2)).mpr
    (show x ≤ constant a m * (δ*(1-log s) + 2*(63*ε+2*ε) + 3*(√M*B)) * t^2 by
      linarith only [hx])
  apply hv.trans
  rw [lossFactor,mul_assoc (constant a m * _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  let k := 3*√M*(4/a^2)
  have hk : 0 ≤ k := by unfold k; positivity
  have hz : 0 ≤ (1+130+k*(1+fee a))*ε*(E/t) := by have := fee_pos ha; positivity
  have hw : 0 ≤ k*3*ε := by positivity
  rw [mul_div_assoc 3 E] at hu
  unfold k at hz hw
  linarith only [hδ, mul_le_mul_of_nonneg_left hu (sqrt_nonneg M),hz,hw]

private theorem Pair.estimate (h : Pair e f t u v r R M m) (hl : CoreLimit e t)
    (hρ : 60 ≤ ρ) (ha : 0 < a) (ha' : a < AStar) (he : ε ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ n in atTop,
      deficit (max (u n) (v n)) (alpha (f n) / alpha (e n)) (speed (e n) (t n) (r n))
        (speed (f n) (t n) (R n)) / (t n)^2 ≤
        lossFactor a M m * ε * (1+excessPos (e n) ρ/t n) := by
  obtain ⟨Z,hc,hz,hr,hR⟩ := h.profile
  have hj := jac_limit h.core h.ref hr hR hc hz he.1
  have hh := h.lapse ε he
  have hh' := (hl.fixed.sub hh).const_mul (price ε)
  rw [sub_self,mul_zero] at hh'
  have hg := h.matching
  unfold Matching at hg
  filter_upwards [h.core,h.ref,h.charge,h.startUpper,h.startLower,hj,
    hh.eventually_const_lt ha',hh'.eventually_lt_const he.1,hg.eventually_lt_const he.1,
    hl.cold.eventually_lt_const (show (0:ℝ) < 1/100 by norm_num)] with
    n hn gn hf hw hw' hj' hA hΔ hd ht'
  have ht := hn.pos
  have hb : 1 < 1+ε*t n := by linarith only [mul_pos he.1 ht]
  have hb' : 1+ε*t n ≤ 1+t n := by linarith only [mul_le_of_le_one_left ht.le he.2]
  have hb'' : 1+ε*t n ≤ 101/100 := by linarith
  have hc' : (1+ε*t n)^6 ≤ 1+63*ε*t n :=
    (pow_six hb.le (by linarith)).trans (by linarith)
  have hA' : a ≤ alpha (e n) := hA.le.trans ((e n).lapse_mono hb.le
    (show (1:ℝ) ≤ 101/100 by norm_num) hb'')
  have hf' := finite hn gn hf ha hA' h.upper hw h.lower.1 h.lower.2 hw'
    he.1 (by linarith) he.1.le hj'
    (show 0 ≤ startError (e n) (f n) (t n) (u n) (v n) from le_max_right _ _)
    ((div_le_iff₀ ht).mp (le_max_left _ _))
  have hk := budget ht (by linarith) hn.scale ha hb hb'' hb' hA.le hc' he.1 hρ
  exact combine ht ha h.lower.1 he.1 (le_max_right _ _) hf' hd.le hΔ.le hk

/-- This conclusion does not need boundedness of excessPos/t. -/
theorem Pair.weighted (h : Pair e f t u v r R M m) (hl : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Weighted e t (fun n => max (u n) (v n)) (fun n => alpha (f n) / alpha (e n))
      (fun n => speed (e n) (t n) (r n)) (fun n => speed (f n) (t n) (R n)) ρ := by
  intro η hη x hx
  let a := AStar/2
  have ha : 0 < a := half_pos AStar_pos
  have ha' : a < AStar := half_lt_self AStar_pos
  let K := lossFactor a M m
  have hK : 0 < K := lossFactor_pos ha h.lower.1
  obtain ⟨ε,hε,hε'⟩ := exists_between (show 0 < min 1 (min η (-x)/K) by
    exact lt_min zero_lt_one (div_pos (lt_min hη (neg_pos.mpr hx)) hK))
  have hu : K*ε < min η (-x) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp (lt_min_iff.mp hε').2
  obtain ⟨hy,hz⟩ := lt_min_iff.mp hu
  filter_upwards [h.estimate hl hρ ha ha' ⟨hε,(lt_min_iff.mp hε').1.le⟩] with n hn
  have ht := scale_pos hl.scale n
  have hv := mul_le_mul_of_nonneg_right hy.le
    (show 0 ≤ excessPos (e n) ρ/t n from div_nonneg (le_max_right _ _) ht.le)
  rw [sub_div,show η*t n*excessPos (e n) ρ / t n ^ 2 = η*(excessPos (e n) ρ/t n) by
    field_simp]
  unfold K at hz hv
  linarith only [hn,hz,hv]

end HawkingRadiation.Density
