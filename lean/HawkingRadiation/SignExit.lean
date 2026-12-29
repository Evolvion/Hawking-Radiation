import HawkingRadiation.SignEntry
import HawkingRadiation.SignCoreSize
import HawkingRadiation.SignMatch
import HawkingRadiation.WaveCertCore

/-! # The single matching product recovered from the two checked ends -/

open Set
noncomputable section
namespace HawkingRadiation.Pack.Schwarzschild

open Response.Endpoint WaveCert

def core (f : Bin) : CoreData := coreData f 10000 1 1 (1/10000)

def spikeRadius : ℚ := 10001/10000

theorem spikeRadius_eq : (spikeRadius:ℝ) = Response.Endpoint.radius := by
  norm_num [spikeRadius,Response.Endpoint.radius]

/-- Row approximation error at the end of the inward march. -/
def rowBudget (j : ℕ) := rowError startRowError j

/-- Error of the complete matching product including the incoming end. -/
def matchBudget (j : ℕ) := 2*rowBudget j + 601/10^15

/-- Error of the scalar component of the complete variation. -/
def variationBudget (j : ℕ) :=
  pairedError startRowError startPairedError j + 66001/10^15 + (601/10^15+2*rowBudget j)

/-- Packed outputs in the order (C,T,Y,U), containing both physical
waves and both variations. The two complex products are computed
pointwise in normalized frequency. -/
def Matched (k x : ℝ) (n : ℕ) (c t y u : State) (e d : ℝ) : Prop :=
  ∃ C T Y U : Vec, c.Valid n x C ∧ t.Valid n x T ∧ y.Valid n x Y ∧ u.Valid n x U ∧
    Match k (dot C Y) (variation C T Y U) e d

variable {f : Bin} {n i m : ℕ} {k x ε δ : ℝ} {c t : State}

theorem accurate_core (hf : scale*k = f.freq x) (hk : 0 < k) (hw : scale*k ≤ 4) :
    (core f).Accurate x (scale*k) (scale*k/10000) 10000 1 1 := by
  have hf' : 0 < f.freq x := hf ▸ mul_pos Response.Endpoint.scale_pos hk
  have hh : f.freq x ≤ 4 := hf ▸ hw
  have h := core_accurate (f := f) (x := x) (H := 10000) (A := 1) (T := 1) (σ := 1/10000)
    (a := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one (by norm_num)
    (by norm_num; rw [abs_of_pos hf']; linarith)
    (by push_cast; rw [abs_of_pos (by positivity)]; linarith)
  rw [← hf] at h
  push_cast at h
  rw [div_one,show (1:ℝ)/10000*(scale*k) = scale*k/10000 by ring] at h
  exact h


theorem finish (h : Track k x n (spikeRadius,c,t) ε δ) (he : ε ≤ 1)
    (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (hc : (core f).dual n i) :
    Matched k x n c t ((core f).result n i) ((core f).tangent n i)
      (2*ε+601/10^15) (δ+66001/10^15+(601/10^15+2*ε)) := by
  obtain ⟨hl,hu,C,T,hC,hT,ho,hT'⟩ := h
  simp only [spikeRadius_eq] at hl hu ho hT'
  obtain ⟨V,U,hv,hv',hy,hu'⟩ := CoreData.dual_ok hn₀ hn hx (accurate_core hf hk hw) hc
  have hi := core_approx hk hw hv hv'
  have hU := core_tangent_size hk hw hv hv' (by norm_num) (by norm_num)
  refine ⟨C,T,V 1,U 1,hC,hT,hy,hu', (match_of_pair hk ho hi).mono ?_ ?_⟩
  · obtain ⟨z,hz,hc',_⟩ := ho
    have hh := N_sub (z • actualC k Response.Endpoint.radius)
      (z • actualC k Response.Endpoint.radius - C)
    rw [sub_sub_cancel,N_mul,hz,one_mul] at hh
    linarith only [hh,hc',he,actualC_bound hk hw radius_gt le_rfl]
  obtain ⟨_,_,he',_⟩ := ho
  have ht := (travel_range hk hw hl hu).2
  have hn' := (N_nonneg _).trans he'
  linarith only [hT',ht,he,mul_le_mul_of_nonneg_left hU hn']


theorem matched_run {R : ℚ} {us : List (ℚ × ℕ)}
    (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (hr : 8 ≤ (R:ℝ))
    (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48)
    (hi : (core f).dual n i) (ho : (tail f R).dual n m)
    (ha : run (advance f n) (start f R n m) us = some (spikeRadius,c,t))
    (he : rowBudget us.length ≤ 1) :
    Matched k x n c t ((core f).result n i) ((core f).tangent n i)
      (matchBudget us.length) (variationBudget us.length) :=
  finish (run_sound ha hx hn hf hk hw (start_ok hn₀ hn hx hf hk hw hr hz hZ ho) he)
    he hn₀ hn hx hf hk hw hi

theorem budgets {j : ℕ} (hj : j ≤ 500) :
    rowBudget j ≤ 1 ∧ matchBudget j ≤ 8/10^13 ∧ variationBudget j ≤ 5/10^10 := by
  have hh : (j:ℝ) ≤ 500 := by exact_mod_cast hj
  have hs := mul_le_mul hh (add_le_add_left hh 1)
    (by positivity) (by norm_num : (0:ℝ) ≤ 500)
  unfold matchBudget variationBudget rowBudget rowError pairedError startRowError
    startPairedError stepError
  constructor
  · linarith only [hh]
  constructor
  · linarith only [hh]
  linarith only [hh,hs]

theorem Matched.mono {y u : State} {e d : ℝ} (h : Matched k x n c t y u ε δ)
    (he : ε ≤ e) (hd : δ ≤ d) : Matched k x n c t y u e d := by
  obtain ⟨C,T,Y,U,hc,ht,hy,hu,hm⟩ := h
  exact ⟨C,T,Y,U,hc,ht,hy,hu,hm.mono he hd⟩

/-- Uniform allowance for a coupled run of at most 500 panels. -/
theorem matched {R : ℚ} {us : List (ℚ × ℕ)}
    (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (hr : 8 ≤ (R:ℝ))
    (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48)
    (hi : (core f).dual n i) (ho : (tail f R).dual n m)
    (ha : run (advance f n) (start f R n m) us = some (spikeRadius,c,t))
    (hj : us.length ≤ 500) :
    Matched k x n c t ((core f).result n i) ((core f).tangent n i)
      (8/10^13) (5/10^10) := by
  obtain ⟨he,h₁,h₂⟩ := budgets hj
  exact (matched_run hn₀ hn hx hf hk hw hr hz hZ hi ho ha he).mono h₁ h₂

end HawkingRadiation.Pack.Schwarzschild
