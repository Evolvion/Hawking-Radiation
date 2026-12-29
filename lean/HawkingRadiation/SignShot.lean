import HawkingRadiation.PackMesh
import HawkingRadiation.SignPoint

/-! # A single checked frequency interval for the endpoint sign -/

open Set
namespace HawkingRadiation.Pack.Schwarzschild

open Response.Endpoint WaveCert

/-- Proposed orders of the normalized frequency and radial series.
Every trial is independently checked by the residual inequalities. -/
def orders (f : Bin) : ℕ × ℕ :=
  if Mesh.top f ≤ 1/5 then (64,58)
  else if Mesh.top f ≤ 3/2 then (80,60)
  else (100,60)

private def stepSize (f : Bin) (r : ℚ) : ℚ :=
  let u := Mesh.top f
  let d := if u ≤ 1/5 then (1:ℚ)/3 else if u ≤ 3/2 then 3/10 else 7/25
  Mesh.down (min ((r-1)*d) (6*(r-1)/(r*u)))

private def targets (f : Bin) (m : ℕ) : ℕ → ℚ → List (ℚ × ℕ)
  | 0,_ => []
  | j+1,r =>
    if r = spikeRadius then [] else
    let s := max (r-stepSize f r) spikeRadius
    (s,m)::targets f m j s

def mesh (f : Bin) (m : ℕ) : List (ℚ × ℕ) :=
  targets f m 180 (Mesh.first f)

def geometry (f : Bin) (n : ℕ) (R : ℚ) (us : List (ℚ × ℕ)) : Bool :=
  let l := f.center - |f.delta|
  let u := f.center + |f.delta|
  decide (0 < n ∧ n ≤ 128 ∧ 0 ≤ f.a ∧ f.a ≤ 2^66 ∧ 0 ≤ f.b ∧ f.b ≤ 2^66 ∧
    us.length ≤ 500 ∧ 8 ≤ R ∧ u ≤ 4 ∧ 32 ≤ l*R ∧ u*R ≤ 48)

/-- Only four fixed-point states need to be retained for spectral
arithmetic. The choice of radius and radial subdivision is internal. -/
def Shot (f : Bin) (n : ℕ) (c t y u : State) : Prop :=
  ∃ R : ℚ, ∃ us : List (ℚ × ℕ), geometry f n R us ∧
    (core f).dual n 8 ∧ (tail f R).dual n 48 ∧
    run (advance f n) (start f R n 48) us = some (spikeRadius,c,t) ∧
    (core f).result n 8 = y ∧ (core f).tangent n 8 = u

/-- The large fixed-point states in the two end tests are frozen once
for the subsequent proof of all the radial panels. -/
def endsOK (f : Bin) (n : ℕ) (R : ℚ) (us : List (ℚ × ℕ)) (a b y u : State) : Bool :=
  geometry f n R us && (core f).dual n 8 && (tail f R).dual n 48 &&
  (tail f R).result n 48 == a && (tail f R).tangent n 48 == b &&
  (core f).result n 8 == y && (core f).tangent n 8 == u

theorem shot (f : Bin) (n : ℕ) (R : ℚ) (us : List (ℚ × ℕ)) (a b c t y u : State)
    (h : endsOK f n R us a b y u)
    (hr : run (advance f n) (R,a,b) us = some (spikeRadius,c,t)) :
    Shot f n c t y u := by
  simp only [endsOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hg,hi⟩,ho⟩,rfl⟩,rfl⟩,hy⟩,hu⟩ := h
  exact ⟨R,us,hg,hi,ho,hr,hy,hu⟩

variable {f : Bin} {n : ℕ} {c t y u : State} {k x : ℝ}

theorem Shot.bounds (s : Shot f n c t y u) :
    0 < n ∧ n ≤ 128 ∧ f.a ∈ Icc 0 (2^66) ∧ f.b ∈ Icc 0 (2^66) := by
  obtain ⟨_,_,h,_⟩ := s
  simp only [geometry,decide_eq_true_eq] at h
  obtain ⟨hn₀,hn,ha,hA,hb,hB,_⟩ := h
  exact ⟨hn₀,hn,⟨ha,hA⟩,⟨hb,hB⟩⟩

theorem Shot.matched (s : Shot f n c t y u)
    (hk : 0 < k) (hx : |x| ≤ 1) (hf : scale*k = f.freq x) :
    Matched k x n c t y u (8/10^13) (5/10^10) := by
  obtain ⟨R,us,hg,hi,ho,hr,rfl,rfl⟩ := s
  simp only [geometry,decide_eq_true_eq] at hg
  obtain ⟨hn₀,hn,_,_,_,_,hj,hR,hw,hz,hZ⟩ := hg
  have ha : 8 ≤ (R:ℝ) := by exact_mod_cast hR
  have hb : 0 < (R:ℝ) := by linarith
  have he : |x * (f.delta:ℝ)| ≤ |(f.delta:ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  have hl : (↑(f.center - |f.delta|):ℝ) ≤ scale*k := by
    rw [hf,Bin.freq,Rat.cast_sub,Rat.cast_abs]
    linarith only [(abs_le.mp he).1]
  have hu : scale*k ≤ (↑(f.center + |f.delta|):ℝ) := by
    rw [hf,Bin.freq,Rat.cast_add,Rat.cast_abs]
    exact add_le_add_right (abs_le.mp he).2 _
  exact Schwarzschild.matched hn₀ hn hx hf hk (hu.trans (by exact_mod_cast hw)) ha
    (le_trans (by exact_mod_cast hz) (mul_le_mul_of_nonneg_right hl hb.le))
    ((mul_le_mul_of_nonneg_right hu hb.le).trans (by exact_mod_cast hZ)) hi ho hr hj

end HawkingRadiation.Pack.Schwarzschild
