import HawkingRadiation.ReferenceWaveInnerPrimitive

/-! # Absolute convergence of the two regularized inner integrals -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Inner
open Throat

variable {A b k s : ℝ}

private def Near (f : ℝ → ℝ) (a : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc (0:ℝ) 1, |f s-a| ≤ K*s

private lemma Near.const (a : ℝ) : Near (fun _ => a) a :=
  ⟨0,le_rfl,fun _ _ => by simp⟩

private lemma Near.add {f g : ℝ → ℝ} (hf : Near f A) (hg : Near g b) :
    Near (fun s => f s+g s) (A+b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,by positivity,fun s hs => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf s hs) (hg s hs))

private lemma Near.mul {f g : ℝ → ℝ} (hf : Near f A) (hg : Near g b) :
    Near (fun s => f s*g s) (A*b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*(D+|b|)+|A| *D,by positivity,fun s hs => ?_⟩
  have hb : |g s| ≤ D+|b| := by
    linarith only [abs_sub_abs_le_abs_sub (g s) b,hg s hs,mul_le_of_le_one_right hD hs.2]
  rw [show f s*g s-A*b=(f s-A)*g s+A*(g s-b) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hf s hs) hb (abs_nonneg _)
    (mul_nonneg hC hs.1.le)) (mul_le_mul_of_nonneg_left (hg s hs)
      (abs_nonneg A))).trans_eq (by ring)

theorem driven_bound (hk : 0 < k) (hs : 0 < s) : |driven k s| ≤ 2*k*s := by
  unfold driven U V
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul]
  have hh := add_le_add (mul_le_mul (abs_sin_le_one (k*s)) (kernel.small_A hs (2*k))
    (abs_nonneg _) zero_le_one) (mul_le_mul (abs_cos_le_one (k*s)) (kernel.small_B hs (2*k))
      (abs_nonneg _) zero_le_one)
  rw [abs_of_pos (by positivity : 0 < 2*k)] at hh
  exact hh.trans_eq (by ring)

private lemma density_near (A b : ℝ) (hk : 0 < k) :
    Near (fun s => s*density1 A b k s) (drift A b k) := by
  have hf : Near factor 1 := ⟨4*π,by positivity,fun _ hs => (factor_mem hs.1).2.2⟩
  have hw : Near (fun s => s^2*W s) 1 :=
    ⟨12*π,by positivity,fun _ hs => (W_scaled hs.1).2.2⟩
  have hv : Near (fun s => sin (k*s)/s) k := by
    refine ⟨k^2,by positivity,fun s hs => ?_⟩
    rw [show sin (k*s)/s-k = (sin (k*s)-k*s)/s by field_simp [hs.1.ne'],abs_div,
      abs_of_pos hs.1,div_le_iff₀ hs.1]
    exact (Outer.sin_linear (mul_pos hk hs.1).le).trans_eq (by ring)
  have hc : Near (fun s => cos (k*s)) 1 := ⟨k,hk.le,fun _ hs => Outer.cos_linear (mul_pos hk hs.1).le⟩
  have hd : Near (driven k) 0 :=
    ⟨2*k,by positivity,fun _ hs => by rw [sub_zero]; exact driven_bound hk hs.1⟩
  have hp := ((Near.const (k*b)).mul hc).add ((Near.const (-4*k/A)).mul hd)
  have hh := (((Near.const (3/A)).mul hf).mul (hv.mul hv)).add
    (((Near.const 2).mul hp).mul hv)
  obtain ⟨C,hC,hu⟩ := ((Near.const (4/A)).mul hw).mul hh
  refine ⟨C,hC,fun s hs => ?_⟩
  dsimp only
  rw [density1,phase_formula hs.1,radial_eq,drift,Finite.bMinus,Finite.cMinus]
  specialize hu s hs
  dsimp only at hu
  rw [← factor_eq] at hu
  apply le_trans _ hu
  apply le_of_eq
  congr 1
  have hx := hs.1
  by_cases ha : A = 0
  · simp [ha]
  field_simp
  ring

theorem density_cont (A b k : ℝ) : ContinuousOn (density1 A b k) (Ioi 0) := by
  intro s hs
  have hc := (dL hs).continuousAt
  have hw := weight_cont hs
  have hd := (ddriven hs k).continuousAt
  refine ContinuousWithinAt.congr (g := density1 A b k)
    (f := fun r => 4*(L r/A*3*sin (k*r)^2 + (k*b*cos (k*r)-4*k/A*driven k r)*
      (sin (k*r)+sin (k*r)))*W r/A) ?_ ?_ ?_
  · fun_prop
  · intro x hx
    rw [density1,phase_formula hx,radial_eq]
  rw [density1,phase_formula hs,radial_eq]

theorem near_int (A b : ℝ) (hk : 0 < k) :
    IntervalIntegrable (fun s => density1 A b k s-drift A b k/s) volume 0 1 := by
  obtain ⟨C,_,hh⟩ := density_near A b hk
  have hc : ContinuousOn (fun s => density1 A b k s-drift A b k/s) (Ioi 0) :=
    (density_cont A b k).sub (continuousOn_const.div continuousOn_id (fun x hx => (show 0 < x from hx).ne'))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine Integrable.mono' (integrableOn_const (C := C) (by rw [Real.volume_Ioc]; finiteness))
    ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs,show density1 A b k s-drift A b k/s =
    (s*density1 A b k s-drift A b k)/s by field_simp [hs.1.ne'],abs_div,abs_of_pos hs.1,
    div_le_iff₀ hs.1]
  exact hh s hs

theorem far_int (ha : 0 < A) (b : ℝ) (hk : 0 < k) : IntegrableOn (density1 A b k) (Ioi 1) := by
  let C := 3/A+(k*|b| + 4*k/A*(2*k))*2
  have hp : 0 ≤ C := by unfold C; positivity
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul (4*C*54/A)
  refine hi.mono' (((density_cont A b k).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hu : 1 < s := hs
  have hv := zero_lt_one.trans hu
  have hl := kernel.bound s hv
  have he : |phase1 A b k s| ≤ (k*|b| + 4*k/A*(2*k))*s := by
    rw [phase_formula hv]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_pos hk,abs_mul,abs_of_pos (by positivity : 0 < 4*k/A)]
    refine (add_le_add (mul_le_mul_of_nonneg_left ((abs_cos_le_one _).trans hu.le)
      (by positivity)) (mul_le_mul_of_nonneg_left (driven_bound hk hv)
        (by positivity))).trans_eq (by ring)
  have hc : |L s/A*3*sin (k*s)^2 + phase1 A b k s*(sin (k*s)+sin (k*s))| ≤ C*s := by
    apply (abs_add_le ..).trans
    have hz := hl.1
    have hh := hl.2.trans ((one_div_le_one_div_of_le zero_lt_one hu.le).trans (by simpa using hu.le))
    rw [abs_of_nonneg (by positivity : 0 ≤ L s/A*3*sin (k*s)^2),abs_mul]
    have hm : |sin (k*s)+sin (k*s)| ≤ 2 := (abs_add_le ..).trans (by linarith [abs_sin_le_one (k*s)])
    refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh ha.le) (by norm_num)) (sin_sq_le_one _) (sq_nonneg _)
        (by positivity)) (mul_le_mul he hm (abs_nonneg _) (by positivity))).trans_eq ?_
    unfold C
    ring
  have hw := Density.W_pos hv
  rw [Real.norm_eq_abs,density1,radial_eq,abs_div,abs_of_pos ha,abs_mul,abs_of_pos hw,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),rpow_neg hv.le,rpow_two]
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num))
    (W_far hu.le) hw.le (by positivity)) ha.le).trans_eq ?_
  field_simp

end HawkingRadiation.ReferenceWave.Inner
