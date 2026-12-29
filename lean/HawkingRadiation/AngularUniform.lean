import HawkingRadiation.AngularIncident

/-! # The uniform angular envelope

The low-frequency estimate gains the charged-core factor. At all
frequencies, one fixed radial interval controls the infinite tail,
and flux bounds the finitely many remaining angular orders. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

variable {e : Exterior} {α δ μ w : ℝ}

private theorem order_bound (h : Matched e α δ μ) (hw : 0 < w)
    (l : ℕ) (hl : 1 ≤ l) (hv : 100*w/α ≤ (l:ℝ)) :
    D (spectrum e) l w ≤ 32768/(l:ℝ)^4 := by
  have hp := h.positive
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl₀ := zero_lt_one.trans_le hl'
  have he : 2 ≤ eigen l := by unfold eigen; nlinarith
  have ht : (l:ℝ)^2 ≤ eigen l := by unfold eigen; nlinarith
  have hs : w^2 ≤ α^2/10000*eigen l := by
    rw [div_le_iff₀ hp] at hv
    linarith [pow_le_pow_left₀ (by positivity) hv 2,
      mul_le_mul_of_nonneg_left ht (sq_nonneg α)]
  obtain ⟨L,R,hc⟩ := h.turning hw he hs
  obtain ⟨z⟩ := scattering e (eigen l) hw
  obtain ⟨X,hX,hq,hu⟩ := hc.transfer (by linarith) hw z
  have c : Column X L R := ⟨hc,hX,hq⟩
  have h₀ : (l:ℝ)^2 ≤ 64*X.p R := by
    have hh := c.boost h he hs
    have hi := c.initial h
    have hj := (c.outer_mono h).2 (show (12:ℝ) ∈ Icc 6 R from ⟨by norm_num,c.far⟩)
      (right_mem_Icc.mpr (by linarith [c.far])) c.far
    linarith [mul_le_mul_of_nonneg_left hi.2.2 (by linarith : 0 ≤ eigen l)]
  have hb : 0 < energy e (eigen l) w := (by positivity : 0 < 2*w^2).trans_le z.lower
  change 4*w^2/(energy e (eigen l) w+2*w^2)/(4*w^2) ≤ _
  rw [div_right_comm,div_self (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [pow_le_pow_left₀ (sq_nonneg _) h₀ 2,sq_nonneg w]

def envelope (α : ℝ) :=
  max (4*factor*constant α) (7500/α^2 + factor*32768)

theorem Matched.bounded (h : Matched e α δ μ) (hw : 0 < w) :
    higher (spectrum e) w ≤ 7500/α^2 + factor*32768 := by
  let N := ⌊100*w/α⌋₊
  let f (n : ℕ) := if n ∈ Finset.range N then 3*N/(4*w^2) else (0:ℝ)
  have hp := h.positive
  have hN : (N:ℝ) ≤ 100*w/α := Nat.floor_le (by positivity)
  have hf : HasSum f ((N:ℝ)*(3*N/(4*w^2))) := by
    have he : HasSum f (∑ n ∈ Finset.range N, f n) := hasSum_sum_of_ne_finset_zero (f := f) (s := Finset.range N)
      (fun _ hn => ite_eq_right hn)
    simpa [f,Finset.sum_ite_of_true] using he
  have hf' : (N:ℝ)*(3*N/(4*w^2)) ≤ 7500/α^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hp] at hN
    field_simp
    linarith [pow_le_pow_left₀ (by positivity) hN 2]
  have hg := summable_majorant.mul_left (3*32768)
  have hs (n : ℕ) : term (spectrum e) w n ≤ f n + 3*32768*majorant n := by
    have hn : (0:ℝ) < n+1 := by positivity
    by_cases h' : n ∈ Finset.range N
    · refine le_trans ?_ (le_add_of_nonneg_right (by unfold majorant; positivity))
      rw [term,D,show f n = _ from ite_eq_left h',← mul_div_assoc]
      have hh : (n:ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp h')
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right (by positivity) (transmission_range e (n+1) hw).2).trans
          (by linarith [(Nat.cast_nonneg (α := ℝ) n)])) (by positivity)
    · have hh : (N:ℝ) ≤ n := by exact_mod_cast le_of_not_gt (mt Finset.mem_range.mpr h')
      have ht : 100*w/α ≤ ((n+1:ℕ):ℝ) := by
        push_cast
        exact (Nat.lt_floor_add_one _).le.trans (by linarith)
      have hd := order_bound h hw (n+1) (by omega) ht
      push_cast at hd
      rw [show f n = 0 from ite_eq_right h',zero_add,term]
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
      unfold majorant
      field_simp
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hu := ((physical e).bound h).summable hw
  refine (hu.tsum_le_tsum hs (hf.summable.add hg)).trans ?_
  rw [hf.summable.tsum_add hg,hf.tsum_eq,tsum_mul_left,factor]
  linarith

theorem uniform (h : Matched e α δ μ) (hw : 0 < w) :
    higher (spectrum e) w ≤ envelope α * min (w^2) 1 := by
  rcases le_total w 1 with ht|ht
  · have hh := pow_le_pow_left₀ hw.le ht 2
    rw [min_eq_left (by simpa using hh)]
    refine (((physical e).bound h).sum_le hw).trans ?_
    have he : (w+e.τ)^2 ≤ 4 := by
      have h₀ := e.temperature
      nlinarith [h₀.1,h₀.2]
    have hc := mul_nonneg factor_nonneg (constant_nonneg α)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_left (4*factor*constant α) _) (sq_nonneg w))
    linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hc (sq_nonneg w))]
  · rw [min_eq_right (one_le_pow₀ ht),mul_one]
    exact (h.bounded hw).trans (le_max_right _ _)

theorem reference_uniform : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ w, 0 < w →
    higher (spectrum (reference τ)) w ≤ envelope (AStar/2)*min (w^2) 1 := by
  filter_upwards [reference_matching] with τ h w hw
  obtain ⟨δ,μ,hm⟩ := h
  exact uniform hm hw

end HawkingRadiation.Angular
