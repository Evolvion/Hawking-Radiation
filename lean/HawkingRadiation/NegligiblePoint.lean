import HawkingRadiation.Replacement
import HawkingRadiation.WallCost

/-!
# Frequency bounds for the negative part of the replacement cost

Near zero use the reduced potential estimate at 1/k and transfer inward
to the fixed cut B. This gives a disk of diameter O((a/B²)²/k²).
Together with the wall estimate it singles out one resolvent diagonal.
For higher frequencies all constants depend only on the speed floor.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer.Negligible

variable {g : ℝ → ℝ} {a B k t h : ℝ}
  {P Q : Solution g k (Ioi t)} {w : Wave g k (Ioi t)}

/-- The diagonal integral uses the true reflecting field at B. -/
def diagonal (z k N φ : ℝ) : ℝ := k ^ 2 * N * φ ^ 2 / (k ^ 2 + z ^ 2)

def lowConstant : ℝ := 6 * exp 3

def highConstant (h : ℝ) : ℝ :=
  diskBound h * (wallBound h + 2 * diskBound h + 1 / h ^ 2)

def lowFactor (h : ℝ) : ℝ := 8 / h ^ 2 * lowConstant

def poleFactor : ℝ := 2 * (4 * lowConstant ^ 2 + 4 * lowConstant + 2)

theorem lowConstant_pos : 0 < lowConstant := by unfold lowConstant; positivity

theorem poleFactor_pos : 0 < poleFactor := by
  have := lowConstant_pos
  unfold poleFactor
  positivity

theorem highConstant_pos (hh : 0 < h) : 0 < highConstant h := by
  unfold highConstant diskBound wallBound
  unfold diskBound
  positivity

theorem lowFactor_pos (hh : 0 < h) : 0 < lowFactor h := by
  unfold lowFactor lowConstant
  positivity

theorem weight_le (hk : 0 < k) : weight k ≤ k ^ 2 := by
  have h₀ : 15 ≤ π ^ 4 :=
    le_trans (by norm_num : (15 : ℝ) ≤ 3 ^ 4) (pow_le_pow_left₀ (by norm_num) pi_gt_three.le 4)
  have he : Spectrum.p k ≤ k ^ 2 := by
    rw [Spectrum.p, div_le_iff₀ (Spectrum.exp_sub_one_pos hk)]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp k) (sq_nonneg k)]
  rw [weight, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 15)).trans
    ((mul_le_mul_of_nonneg_right h₀ (sq_nonneg k)).trans_eq (mul_comm ..))

private theorem deficit_le (ho : Outgoing P) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) (Q : Solution g k (Ioi t)) : P.N a - P.D Q a ≤ P.N a := by
  rw [ho.wall_eq ht hk ha]
  exact sub_le_self _ (div_nonneg (ho.N_pos ht.le hk ha).le (Complex.normSq_nonneg _))

private theorem deficit_sigma (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t)
    (hk : 0 < k) (ha : t < a) :
    P.N a - P.D Q a ≤ P.N a * (Complex.normSq (P.M a) + 2 * (P.M a).im) := by
  have hn := ho.N_pos ht.le hk ha
  have hm : 0 ≤ (P.M a).im := by rw [ho.M_im ht.le ha]; positivity
  have hp : 0 < P.σ a := by
    unfold Solution.σ
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
      (Complex.normSq_nonneg _)) (by positivity)
  have hs : P.σ a - 1 ≤ Complex.normSq (P.M a) + 2 * (P.M a).im := by
    have hu : (t / a) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg ht.le (ht.trans ha).le)
      ((div_le_one (ht.trans ha)).mpr ha.le)
    unfold Solution.σ
    linarith only [mul_le_mul_of_nonneg_right hu hm]
  have he : 1 - 1 / P.σ a ≤ P.σ a - 1 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp]
    nlinarith [sq_nonneg (P.σ a - 1)]
  refine (sub_le_sub_left (ho.wall_bound hi ht hk ha) _).trans ?_
  exact (show P.N a - P.N a / P.σ a = P.N a * (1 - 1 / P.σ a) by ring).trans_le
    (mul_le_mul_of_nonneg_left (he.trans hs) hn.le)

/-- Once k B ≥ h, either the wall itself or the cut h/k supplies
a frequency-independent bound for the density. -/
theorem high_deficit (ho : Outgoing P) (hi : Incoming Q) (hw : Reflecting w a)
    (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hh : 0 < h)
    (hf : ∀ r ∈ Icc a B, h ≤ g r) (hb : h ≤ k * B) :
    P.N a - P.D Q a ≤ highConstant h * (k * a) ^ 2 := by
  have hn := ho.N_pos ht.le hk ha
  have hd : 0 < diskBound h := by unfold diskBound; positivity
  have hw₀ : 0 ≤ wallBound h := by unfold wallBound; positivity
  rcases le_total (k * a) h with hka | hka
  · have h₁ : a ≤ h / k := (le_div_iff₀ hk).mpr (by linarith)
    have h₂ : h / k ≤ B := (div_le_iff₀ hk).mpr (by linarith)
    have h₃ (r : ℝ) (hr : r ∈ Icc a (h / k)) := hf r ⟨hr.1, hr.2.trans h₂⟩
    have hN : P.N a ≤ diskBound h :=
      ho.density_at_cut hw hg hk ha h₁ hh h₃ (mul_div_cancel₀ _ hk.ne')
    have hM := ho.impedance_bound hw hg hk ha h₁ hh h₃ (mul_div_cancel₀ _ hk.ne')
    refine (deficit_sigma ho hi ht hk ha).trans ?_
    rw [ho.M_im ht.le ha, highConstant, mul_assoc (diskBound h)]
    refine mul_le_mul hN ?_ (add_nonneg (Complex.normSq_nonneg _) (by positivity)) hd.le
    linarith only [hM, mul_le_mul_of_nonneg_left hN (sq_nonneg (k * a)),
      mul_nonneg (show 0 ≤ 1 / h ^ 2 by positivity) (sq_nonneg (k * a))]
  · have ha₀ := ht.trans ha
    have hp (x : ℝ) (hx : x ∈ Icc a a) : 0 < w.u x := by
      rw [le_antisymm hx.2 hx.1, hw.1]; norm_num
    have hN : P.N a ≤ diskBound h := by
      refine (ho.wall_density hw hg hk ha le_rfl hp).trans ?_
      rw [H, hw.1, mul_one, diskBound]
      have hv : tail g a / k ≤ 3 / h := by
        refine (div_le_div_of_nonneg_right (hg.tail_bound ha) hk.le).trans ?_
        rw [← div_mul_eq_div_div, mul_comm a k]
        exact div_le_div_of_nonneg_left (by norm_num) hh hka
      exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hv) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith : h * (5/6) ≤ k * a) 2)
    refine ((deficit_le ho ht hk ha Q).trans hN).trans ?_
    rw [highConstant, mul_assoc]
    apply le_mul_of_one_le_right hd.le
    have he : 1 ≤ 1 / h ^ 2 * (k * a) ^ 2 := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hh.le hka 2
    linarith only [he, mul_nonneg (add_nonneg hw₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      hd.le)) (sq_nonneg (k * a))]

/-- The small-frequency disk uses the inward-transfer estimate, avoiding
the exponential tail bound at k B near zero. -/
theorem low_disk (ho : Outgoing P) (hw : Reflecting w a)
    (hg : Speed g t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B) (hh : 0 < h)
    (hh' : h ≤ 1) (hf : ∀ r ∈ Icc a B, h ≤ g r) (hb : k * B ≤ h) :
    Complex.normSq (P.M a - (θ w a B : ℂ)) ≤
      lowConstant * ((a / B ^ 2) ^ 2 / k ^ 2) * (P.M a).im := by
  have ha₀ := hg.radius_pos ha
  have hB := ha₀.trans_le hab
  have hp (x : ℝ) (hx : x ∈ Icc a B) : 0 < w.u x :=
    lt_of_lt_of_le (by norm_num) (hw.field_floor hg hk ha hh hf hb hx)
  have he := ho.small_frequency hg hk (ha.trans_le hab) (hb.trans hh')
  have hu := hw.field_floor hg hk ha hh hf hb (right_mem_Icc.mpr hab)
  have h₀ := hp B (right_mem_Icc.mpr hab)
  have hF := Complex.normSq_pos.mpr (ho.F_ne_zero hg.start hk ha)
  have h₁ : k ^ 2 * B ^ 4 * Complex.normSq (P.field B) ≤ lowConstant * w.u B ^ 2 := by
    refine he.trans ?_
    unfold lowConstant
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2 * w.u B ^ 2 by nlinarith)
      (exp_pos 3).le]
  rw [ho.reduction hw hg hk ha hab hp, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, ho.M_im hg.start ha,
    Solution.N]
  field_simp
  linarith

theorem low_bounds (ho : Outgoing P) (hw : Reflecting w a)
    (hg : Speed g t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B) (hh : 0 < h)
    (hh' : h ≤ 1) (hf : ∀ r ∈ Icc a B, h ≤ g r) (hb : k * B ≤ h) :
    k ^ 4 * B ^ 4 * P.N a ≤ lowConstant ∧
    Complex.normSq (P.M a) + 2 * (P.M a).im ≤ 8 / h ^ 2 * (k * a) ^ 2 +
      (2 * (lowConstant * ((a / B ^ 2) ^ 2 / k ^ 2)) ^ 2 +
        2 * (lowConstant * ((a / B ^ 2) ^ 2 / k ^ 2))) := by
  have ha₀ := hg.radius_pos ha
  have hB := ha₀.trans_le hab
  have hN := ho.N_pos hg.start hk ha
  have hM : 0 < (P.M a).im := by rw [ho.M_im hg.start ha]; positivity
  have hd := low_disk ho hw hg hk ha hab hh hh' hf hb
  rw [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero] at hd
  let d := lowConstant * ((a / B ^ 2) ^ 2 / k ^ 2)
  have hi : (P.M a).im ≤ d := le_of_mul_le_mul_right
    ((le_add_of_nonneg_left (mul_self_nonneg _)).trans hd) hM
  constructor
  · rw [ho.M_im hg.start ha] at hi
    unfold d at hi
    field_simp at hi
    linarith
  · have hθ := hw.θ_bounds hg hk ha hab hh hf hb
    have he := pow_le_pow_left₀ hθ.1 hθ.2 2
    rw [show (2 * k * a / h) ^ 2 = 4 / h ^ 2 * (k * a) ^ 2 by ring] at he
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hi (hM.le.trans hi))
    rw [Complex.normSq_apply, show 8 / h ^ 2 = 2 * (4 / h ^ 2) by ring]
    unfold d at hi hd'
    nlinarith only [hd', hi, he, sq_nonneg ((P.M a).re - 2 * θ w a B),
      sq_nonneg (P.M a).im]

/-- Saturation of the trivial bound for the deficit at k ≪ z leaves
a single rational factor for the diagonal comparison. -/
private theorem interpolate {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    min 1 (v + (2 * (c * u) ^ 2 + 2 * (c * u))) ≤
      v + (4 * c ^ 2 + 4 * c + 2) * (u / (1 + u)) := by
  have h₀ : 0 < 1 + u := by positivity
  rcases le_total u 1 with h | h
  · refine (min_le_right _ _).trans (add_le_add_right ?_ _)
    have h₁ : u ≤ 2 * (u / (1 + u)) := by
      rw [← mul_div_assoc, le_div_iff₀ h₀]
      nlinarith
    have h₂ : u ^ 2 ≤ u := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₁) (sq_nonneg c),
      mul_le_mul_of_nonneg_left h₁ hc, div_nonneg hu h₀.le]
  · refine (min_le_left _ _).trans ?_
    have h₁ : 1 ≤ 2 * (u / (1 + u)) := by
      rw [← mul_div_assoc, le_div_iff₀ h₀]
      linarith
    linarith only [h₁, hv, mul_nonneg (show 0 ≤ 4 * c ^ 2 + 4 * c by positivity)
      (div_nonneg hu h₀.le)]

theorem low_deficit (ho : Outgoing P) (hi : Incoming Q) (hw : Reflecting w a)
    (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B) (hh : 0 < h)
    (hh' : h ≤ 1) (hf : ∀ r ∈ Icc a B, h ≤ g r) (hb : k * B ≤ h) :
    P.N a - P.D Q a ≤ P.N a * (8 / h ^ 2 * (k * a) ^ 2 +
      (poleFactor / 2) * ((a / B ^ 2) ^ 2 / (k ^ 2 + (a / B ^ 2) ^ 2))) := by
  have hN := ho.N_pos hg.start hk ha
  have hm := (low_bounds ho hw hg hk ha hab hh hh' hf hb).2
  have he := (deficit_sigma ho hi ht hk ha).trans (mul_le_mul_of_nonneg_left hm hN.le)
  let u := (a / B ^ 2) ^ 2 / k ^ 2
  have hu : 0 ≤ u := by unfold u; positivity
  have ht' := interpolate hu (show 0 ≤ 8 / h ^ 2 * (k * a) ^ 2 by positivity)
    lowConstant_pos.le
  rw [show u / (1 + u) = (a / B ^ 2) ^ 2 / (k ^ 2 + (a / B ^ 2) ^ 2) by
    unfold u; field_simp, show 4 * lowConstant ^ 2 + 4 * lowConstant + 2 =
      poleFactor / 2 by unfold poleFactor; ring] at ht'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht' hN.le)
  rw [mul_min_of_nonneg _ _ hN.le, mul_one]
  exact le_min (deficit_le ho ht hk ha Q) he

theorem low_weighted (ho : Outgoing P) (hi : Incoming Q) (hw : Reflecting w a)
    (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B) (hB : 1 ≤ B)
    (hh : 0 < h) (hh' : h ≤ 1) (hf : ∀ r ∈ Icc a B, h ≤ g r) (hb : k * B ≤ h) :
    (P.N a - P.D Q a) * weight k ≤ lowFactor h * a ^ 2 +
      poleFactor * (a / B ^ 2) ^ 2 * diagonal (a / B ^ 2) k (P.N a) (w.u B) := by
  have hn := ho.N_pos hg.start hk ha
  have hw₁ := weight_le hk
  have hp := poleFactor_pos
  have hN : k ^ 4 * P.N a ≤ lowConstant := by
    refine le_trans ?_ (low_bounds ho hw hg hk ha hab hh hh' hf hb).1
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hB)) hn.le
  have hu : 1 ≤ 2 * w.u B ^ 2 := by
    nlinarith [hw.field_floor hg hk ha hh hf hb (right_mem_Icc.mpr hab)]
  refine (mul_le_mul_of_nonneg_right (low_deficit ho hi hw hg ht hk ha hab hh hh' hf hb)
    (weight_pos hk).le).trans ?_
  refine (mul_le_mul_of_nonneg_left hw₁ (by positivity)).trans ?_
  rw [mul_add (P.N a), add_mul]
  refine add_le_add ?_ ?_
  · unfold lowFactor
    linarith only [mul_le_mul_of_nonneg_left hN
      (show 0 ≤ 8 / h ^ 2 * a ^ 2 by positivity)]
  · unfold diagonal
    have h₀ : 0 < k ^ 2 + (a / B ^ 2) ^ 2 := by positivity
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]

/-- Integrable bulk profile independent of the wall and the exterior. -/
def bulk (h k : ℝ) : ℝ := highConstant h * (k ^ 2 * weight k) +
  lowFactor h * (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) k

theorem pointwise (ho : Outgoing P) (hi : Incoming Q) (hw : Reflecting w a)
    (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B) (hB : 1 ≤ B)
    (hh : 0 < h) (hh' : h ≤ 1) (hf : ∀ r ∈ Icc a B, h ≤ g r) :
    max (-((P.D Q a - P.N a) / t * weight k)) 0 ≤
      a ^ 2 / t * bulk h k + poleFactor * (a / B ^ 2) ^ 2 / t *
        diagonal (a / B ^ 2) k (P.N a) (w.u B) := by
  have hn := ho.N_pos hg.start hk ha
  have hp := poleFactor_pos
  have hp' := highConstant_pos hh
  have hp'' := lowFactor_pos hh
  have hw' := weight_pos hk
  have h₁ : 0 ≤ diagonal (a / B ^ 2) k (P.N a) (w.u B) := by unfold diagonal; positivity
  have h₂ : 0 ≤ (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) k :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  unfold bulk
  refine max_le ?_ (by positivity)
  rw [← neg_mul, ← neg_div, neg_sub, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [mul_add (a ^ 2)]
  rcases le_total (k * B) h with hb | hb
  · have hk₁ : k ∈ Ioc (0:ℝ) 1 := ⟨hk, (le_mul_of_one_le_right hk.le hB).trans
      (hb.trans hh')⟩
    rw [indicator_of_mem hk₁, mul_one]
    refine (low_weighted ho hi hw hg ht hk ha hab hB hh hh' hf hb).trans ?_
    exact add_le_add_left ((mul_comm _ _).trans_le (le_add_of_nonneg_left (by positivity))) _
  · refine (mul_le_mul_of_nonneg_right (high_deficit ho hi hw hg ht hk ha hh hf hb)
      hw'.le).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (show highConstant h * (k * a) ^ 2 * weight k =
      a ^ 2 * (highConstant h * (k ^ 2 * weight k)) by ring).trans_le
      (le_add_of_nonneg_right (by positivity))

end HawkingRadiation.Transfer.Negligible
