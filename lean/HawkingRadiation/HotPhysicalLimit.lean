import HawkingRadiation.HotPhysicalWave

/-! No asymptotic phase is chosen. The two free-end conditions imply
convergence of the norms of the incoming and outgoing projections. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Complex Set Transfer Filter
open scoped Topology

variable {g : ℝ → ℝ} {k a b t r : ℝ} {P Q : Solution g k (Ioi t)}

private lemma free_parts {l : Filter ℝ} {u v : ℝ → ℂ} {ε : ℝ}
    (h : FreeEnd l u v ε) :
    Tendsto (fun r => ‖(u r+I*v r)/2‖) l (𝓝 (Real.sqrt ((2-2*ε)/4))) ∧
    Tendsto (fun r => ‖(u r-I*v r)/2‖) l (𝓝 (Real.sqrt ((2+2*ε)/4))) := by
  have he : normSq 2 = 4 := by norm_num [normSq_apply]
  constructor
  · apply (((h.trace.sub (h.area.const_mul 2)).div_const 4).sqrt).congr
    intro r
    rw [norm_def, normSq_div, he]
    congr 2
    simp only [normSq_apply, wedge, add_re, add_im, mul_re, mul_im, I_re, I_im]
    ring
  · apply (((h.trace.add (h.area.const_mul 2)).div_const 4).sqrt).congr
    intro r
    rw [norm_def, normSq_div, he]
    congr 2
    simp only [normSq_apply, wedge, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    ring

lemma incoming_parts (hi : Incoming Q) (ht : 0 < t) :
    Tendsto (fun r => ‖leftWave Q r‖) (𝓝[>] t) (𝓝 t) ∧
    Tendsto (fun r => ‖rightWave Q r‖) (𝓝[>] t) (𝓝 0) := by
  obtain ⟨hl,hr⟩ := free_parts hi
  norm_num only [Real.sqrt_zero,Real.sqrt_one] at hl hr
  have hu : Tendsto (fun r : ℝ => ‖(r:ℂ)‖) (𝓝[>] t) (𝓝 t) := by
    have hh : Tendsto (fun r : ℝ => r) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
    simpa [Real.norm_of_nonneg ht.le] using hh.ofReal.norm
  constructor
  · have hh := hu.mul hl
    rw [mul_one] at hh
    exact hh.congr fun r => by rw [← norm_mul,leftWave,div_mul_eq_mul_div,mul_div_assoc]
  · have hh := hu.mul hr
    rw [mul_zero] at hh
    exact hh.congr fun r => by rw [← norm_mul,rightWave,div_mul_eq_mul_div,mul_div_assoc]

private lemma field_zero (ho : Outgoing P) (hg : Speed g t) :
    Tendsto (fun r => ‖P.field r‖) atTop (𝓝 0) := by
  have ht := (FreeEnd.trace ho).sqrt.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop t] with r hr
  have h := hg.radius_pos hr
  rw [id_eq,le_div_iff₀ h, P.reduced_norm]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← normSq_eq_norm_sq,mul_comm (normSq _)]
  exact le_add_of_nonneg_right (normSq_nonneg _)

private lemma shear_zero (ho : Outgoing P) (hg : Speed g t) (hk : 0 < k) :
    Tendsto (fun r => ‖I*((g r/k:ℝ):ℂ)*P.field r/2‖) atTop (𝓝 0) := by
  have he := ((field_zero ho hg).const_mul (1/k)).div_const 2
  rw [mul_zero,zero_div] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_gt_atTop t] with r hr
  rw [norm_div,norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg
    (div_nonneg (hg.pos hr).le hk.le), show ‖(2:ℂ)‖ = 2 by norm_num]
  gcongr
  exact hg.le hr

lemma outgoing_parts (ho : Outgoing P) (hg : Speed g t) (hk : 0 < k) :
    Tendsto (fun r => ‖leftWave P r‖) atTop (𝓝 0) ∧
    Tendsto (fun r => ‖rightWave P r‖) atTop (𝓝 1) := by
  obtain ⟨hl,hr⟩ := free_parts ho
  norm_num only [Real.sqrt_zero,Real.sqrt_one] at hl hr
  have h₁ (r : ℝ) : P.reducedField r = r*P.field r := by
    apply Complex.ext <;> simp [Solution.reducedField,Wave.Y,Solution.field]
  have h₂ (r : ℝ) : P.reducedVelocity r =
      ((g r/k:ℝ):ℂ)*P.field r+r*P.velocity r := by
    apply Complex.ext <;> simp only [Solution.reducedVelocity,Wave.Z,Solution.field,Solution.velocity,
      add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im] <;> ring
  constructor
  · refine hl.congr_dist (squeeze_zero (fun r => dist_nonneg) ?_ (shear_zero ho hg hk))
    intro r
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [h₁,h₂,leftWave]
    congr 1
    ring
  · refine hr.congr_dist (squeeze_zero (fun r => dist_nonneg) ?_ (shear_zero ho hg hk))
    intro r
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [h₁,h₂,rightWave,← norm_neg (I*_ * _ /2)]
    congr 1
    ring

private lemma pair_norm_limit {A B U V : ℕ → ℂ} {M : ℝ}
    (hA : ∀ n, 0 < ‖A n‖) (hB : ∀ n, ‖B n‖ ≤ ‖A n‖)
    (hU : Tendsto (fun n => ‖U n‖) atTop (𝓝 M))
    (hV : Tendsto (fun n => ‖V n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖A n*U n-B n*V n‖/‖A n‖) atTop (𝓝 M) := by
  refine hU.congr_dist (squeeze_zero (fun n => dist_nonneg) ?_ hV)
  intro n
  have he := abs_norm_sub_norm_le (A n*U n) (A n*U n-B n*V n)
  rw [sub_sub_cancel,norm_mul,norm_mul] at he
  rw [Real.dist_eq, ← mul_div_cancel_left₀ ‖U n‖ (hA n).ne',
    ← sub_div,abs_div,abs_of_pos (hA n),div_le_iff₀' (hA n)]
  exact he.trans (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg _))

/-- The finite transfer probabilities converge along *any* jointly exhausting
sequence of segments. The two comparisons use separate conserved determinants. -/
theorem transmission_limit (ho : Outgoing P) (hi : Incoming Q) (hg : Speed g t)
    (ht : 0 < t) (hk : 0 < k) {R : ℝ} (hR : t < R)
    {a b : ℕ → ℝ} (ha : ∀ n, t < a n)
    (ha' : Tendsto a atTop (𝓝 t)) (hb : Tendsto b atTop atTop)
    (p : ∀ n, LeadFlow (a n) (b n) (k:ℂ)) (hv : ∀ n, (p n).v = fun r => 1/g r) :
    Tendsto (fun n => 1/‖(p n).a (b n)‖^2) atTop (𝓝 (P.transmission Q R)) := by
  have ha'' : Tendsto a atTop (𝓝[>] t) := tendsto_nhdsWithin_iff.mpr ⟨ha',.of_forall ha⟩
  have hp (n : ℕ) : 0 < ‖rightWave P (a n)‖ := by
    have hh := ho.area ht.le (ha n)
    by_contra! h
    have hz := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have h₀ := norm_eq_zero.mp (le_antisymm ((wave_flux P ho ht.le (ha n)).trans h)
      (norm_nonneg _))
    have hpos := ofReal_ne_zero.mpr (ht.trans (ha n)).ne'
    rw [rightWave,mul_eq_zero] at hz
    rw [leftWave,mul_eq_zero] at h₀
    have hu : P.field (a n) = 0 := by
      have hh₁ := hz.resolve_left (div_ne_zero hpos (by norm_num))
      have hh₂ := h₀.resolve_left (div_ne_zero hpos (by norm_num))
      linear_combination hh₁/2+hh₂/2
    simp [hu,wedge] at hh
  have hu := incoming_parts hi ht
  have h₁ : Tendsto (fun n => ‖P.incident Q R‖/‖rightWave P (a n)‖) atTop (𝓝 t) := by
    refine (pair_norm_limit (A := fun n => rightWave P (a n))
      (B := fun n => leftWave P (a n))
      (U := fun n => leftWave Q (a n)) (V := fun n => rightWave Q (a n))
      hp (fun n => wave_flux P ho ht.le (ha n))
      (hu.1.comp ha'') (hu.2.comp ha'')).congr ?_
    intro n
    rw [← wave_incident P Q hk,Solution.incident,Solution.incident,P.W_eq Q ht.le (ha n) hR]
  have hw := outgoing_parts ho hg hk
  have h₂ : Tendsto (fun n => ‖rightWave P (a n)‖/‖(p n).a (b n)‖) atTop (𝓝 1) := by
    have ha₁ (n : ℕ) := (p n).lower (by simp) _ (right_mem_Icc.mpr (p n).order)
    have ha₂ (n : ℕ) := (p n).flux (by simp) _ (right_mem_Icc.mpr (p n).order)
    refine (pair_norm_limit (A := fun n => (p n).a (b n)) (B := fun n => (p n).b (b n))
      (U := fun n => rightWave P (b n)) (V := fun n => leftWave P (b n))
      (fun n => zero_lt_one.trans_le (ha₁ n)) ?_ (hw.2.comp hb) (hw.1.comp hb)).congr ?_
    · intro n
      nlinarith [ha₁ n,ha₂ n,norm_nonneg ((p n).b (b n))]
    · intro n
      rw [finite_pairing P ht.le (ha n) (p n) (hv n)]
  have hn : ‖P.incident Q R‖ ≠ 0 := by
    intro hz
    have he := (ho.transmission_bounds hi ht hk hR).1
    simp [Solution.transmission, normSq_eq_norm_sq,hz] at he
  have hh := ((h₁.mul h₂).pow 2).div_const (‖P.incident Q R‖^2)
  rw [mul_one] at hh
  rw [Solution.transmission,normSq_eq_norm_sq]
  refine hh.congr ?_
  intro n
  rw [div_mul_div_cancel₀ (hp n).ne', div_pow, div_right_comm, div_self (pow_ne_zero 2 hn)]

end HawkingRadiation.Uniform
