import HawkingRadiation.ProfileCertCoeff

/-! # Bounds for the rounded wave coefficients -/

open Set
noncomputable section
namespace HawkingRadiation.ProfileCert.Panel

variable {q : Panel} {cfg : Box} {x y : ℝ} {a b prev next k : ℤ}

private theorem fit_of_error {n : ℤ} {z : ℝ} (h : |(n:ℝ)-z| ≤ 1)
    (hz : |z| ≤ (Pack.unit:ℝ)*64) : n.natAbs ≤ Pack.limit := by
  have hh := (abs_sub_abs_le_abs_sub (n:ℝ) z).trans h
  have hn : |(n:ℝ)| ≤ (Pack.limit:ℝ) := by
    linarith only [hh,hz,show (Pack.unit:ℝ)*64+1 ≤ Pack.limit by norm_num [Pack.unit,Pack.limit]]
  have hn' : |n| ≤ (Pack.limit:ℤ) := by exact_mod_cast hn
  rw [← Int.natCast_natAbs] at hn'
  exact Int.ofNat_le.mp hn'

theorem Shape.lead_fit (s : q.Shape) : Pack.rateFit q.lead := by
  have he := s.scale
  have hu := Pack.unit_pos
  have hf := fit_of_error s.lead_err (by
    rw [abs_mul,abs_of_pos hu,abs_of_pos he.1]
    exact mul_le_mul_of_nonneg_left (he.2.trans (by norm_num)) hu.le)
  simp [Pack.rateFit,lead,hf,show Pack.unit ≤ Pack.limit by norm_num [Pack.unit,Pack.limit]]

theorem Shape.damp_fit (s : q.Shape) : Pack.rateFit q.damp := by
  have he := s.scale
  have hu := Pack.unit_pos
  have hf := fit_of_error s.damp_err (by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*Pack.unit),abs_of_pos he.1]
    nlinarith only [mul_le_mul_of_nonneg_left he.2 hu.le,hu])
  simp [Pack.rateFit,damp,hf]

theorem freq_edges (ha : a ∈ Icc 0 (2^66)) (hb : b ∈ Icc 0 (2^66)) :
    |((a+b:ℤ):ℝ)/2^65| ≤ 4 ∧ |((b-a:ℤ):ℝ)/2^65| ≤ 4 := by
  have bound (z : ℤ) (hz : -(2^67) ≤ z ∧ z ≤ 2^67) : |(z:ℝ)/2^65| ≤ 4 := by
    have hu : |(z:ℝ)| ≤ 2^67 := by exact_mod_cast abs_le.mpr hz
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^65),div_le_iff₀ (by norm_num)]
    exact hu.trans (by norm_num)
  simp only [mem_Icc] at ha hb
  exact ⟨bound _ (by omega),bound _ (by omega)⟩

theorem freq_le (ha : a ∈ Icc 0 (2^66)) (hb : b ∈ Icc 0 (2^66))
    (hx : |x| ≤ 1) : |freq a b x| ≤ 8 := by
  obtain ⟨h₁,h₂⟩ := freq_edges ha hb
  rw [show freq a b x = ((a+b:ℤ):ℝ)/2^65 + x*(((b-a:ℤ):ℝ)/2^65) by
    simp only [freq,Int.cast_add,Int.cast_sub]; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add h₁ (mul_le_mul hx h₂ (abs_nonneg _) zero_le_one)).trans (by norm_num)

private theorem Shape.coeff_fit (s : q.Shape) (hp : |unit prev| ≤ 8)
    (hn : |unit next| ≤ 8) (hk : |(k:ℝ)/2^65| ≤ 4) :
    (q.coeff prev next k).natAbs ≤ Pack.limit := by
  have hr := s.scale
  have hw := s.width
  have hu := Pack.unit_pos
  apply fit_of_error (s.coeff_err prev next k)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hu,abs_of_pos hw.1]
  have hh : |unit next + q.ratio*unit prev| ≤ 16 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos hr.1]
    exact (add_le_add hn (mul_le_mul hr.2 hp (abs_nonneg _) zero_le_one)).trans (by norm_num)
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hw.2 hu.le) hh
    (abs_nonneg _) (by positivity)) hk (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

private theorem Shape.row_fit (s : q.Shape) (ha : a ∈ Icc 0 (2^66))
    (hb : b ∈ Icc 0 (2^66)) (hp : |unit prev| ≤ 8) (hn : |unit next| ≤ 8) :
    (q.row a b prev next).1.natAbs ≤ Pack.limit ∧
    (q.row a b prev next).2.natAbs ≤ Pack.limit := by
  obtain ⟨h₁,h₂⟩ := freq_edges ha hb
  exact ⟨s.coeff_fit hp hn h₁,s.coeff_fit hp hn h₂⟩

theorem turn_length (q : Panel) (a b prev : ℤ) (v : List ℤ) :
    (q.turn a b prev v).length = v.length+1 := by
  induction v generalizing prev with
  | nil => rfl
  | cons c v ih => simp only [turn,List.length_cons,ih]

theorem Shape.turn_fit (s : q.Shape) (h : Checked cfg q)
    (ha : a ∈ Icc 0 (2^66)) (hb : b ∈ Icc 0 (2^66)) : Pack.rateFit (q.turn a b 0 q.T) := by
  have aux (v : List ℤ) (prev : ℤ) (hp : |unit prev| ≤ 8)
      (hv : ∀ c ∈ v, |unit c| ≤ 8) :
      ∀ p ∈ q.turn a b prev v, p.1.natAbs ≤ Pack.limit ∧ p.2.natAbs ≤ Pack.limit := by
    induction v generalizing prev with
    | nil =>
      simp only [turn,List.mem_singleton,forall_eq]
      exact s.row_fit ha hb hp (by norm_num [unit_zero])
    | cons c v ih =>
      have hc := hv c List.mem_cons_self
      intro p hq
      rcases List.mem_cons.mp hq with rfl|ht
      · exact s.row_fit ha hb hp hc
      exact ih c hc (fun d hd => hv d (List.mem_cons_of_mem _ hd)) p ht
  simp only [Pack.rateFit,turn_length,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨Nat.succ_le_succ h.size,aux q.T 0 (by norm_num [unit_zero]) h.coordinates.2.2⟩

end HawkingRadiation.ProfileCert.Panel
