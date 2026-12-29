import HawkingRadiation.WaveCertCoreCheck

/-! # Exact scaled core operator and perturbation estimates -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

/-- With h=1/n and t=a/(τ n), the denominator is
(1+h y)(1+t y). Its constant term is one, even for the first variation. -/
def coreGauge (β ξ h t y : ℝ) : Gauge ℝ :=
  let p := (1+h*y)*(1+t*y)
  let q := 2*h-t+(3*h^2-h*t)*y+h^3*y^2
  ⟨p,β*p,β*q,2*h*(1+t*y),ξ*p⟩

theorem K_zero : K 0 = 0 := by simp [K,J]

theorem K_free : K (free (-1)) = 0 := by
  ext1 <;> simp [K,J,free,Complex.I_mul_I]

theorem K_cut (P : Pack.Field) (x y : ℝ) (h : K (P.val x 0) = 0) :
    K (P.val x y) = y • K ((cut P).val x y) := by
  rw [cut_eq]
  have hk (u v : Vec) : K (u+y • v) = K u + y • K v := by
    ext1 <;> simp only [K,J,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Complex.real_smul,smul_eq_mul] <;> ring
  rw [hk,h,zero_add]

theorem N_K (u : Vec) : N (K u) ≤ 2*N u := by
  refine (N_triangle ..).trans ?_
  rw [N_J,N_mul,Complex.norm_I,one_mul,two_mul]

variable {r s : Gauge ℝ} {β ξ η ρ τ a y : ℝ} {d u v w : Vec}

theorem Gauge.identity (hy : 0 < y) (hk : K u = y • K w)
    (hp : r.pole = r.lead * β) (ht : r.turn = r.lead * (ρ-β/y))
    (hd : r.drag = r.lead * (2/(η+y))) (hf : r.force = r.lead * ξ) :
    r.residual d u w v = r.lead • (d - (coreRhs ρ β η y u + ξ • J v)) := by
  have hw : r.pole • K w = r.lead • ((β/y) • K u) := by
    rw [hk,smul_smul (β/y) y,div_mul_cancel₀ _ hy.ne',hp,mul_smul]
  rw [residual,hw,ht,hd,hf]
  ext1 <;> simp only [coreRhs,K,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Complex.real_smul,smul_eq_mul] <;> push_cast <;> ring

def physicalGauge (β ξ η a τ y : ℝ) := coreGauge β ξ (1/η) (a/(τ*η)) y

theorem physical_lead (hη : 0 < η) (hτ : 0 < τ) (ha : 0 ≤ a) (hy : 0 < y) :
    1 ≤ (physicalGauge β ξ η a τ y).lead :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))

theorem physical_identity (hη : 0 < η) (hτ : 0 < τ) (ha : 0 ≤ a)
    (hy : 0 < y) (hk : K u = y • K w) :
    (physicalGauge β ξ η a τ y).residual d u w v =
      (physicalGauge β ξ η a τ y).lead •
        (d - (coreRhs (coreRate β η a τ y) β η y u + ξ • J v)) := by
  apply Gauge.identity hy hk <;> simp only [physicalGauge,coreGauge,coreRate] <;>
    field_simp
  ring


structure Gauge.Near (p q : Gauge ℝ) : Prop where
  lead : |p.lead-q.lead| ≤ tol
  pole : |p.pole-q.pole| ≤ tol
  turn : |p.turn-q.turn| ≤ tol
  drag : |p.drag-q.drag| ≤ tol
  force : |p.force-q.force| ≤ tol

theorem Gauge.Near.error (h : r.Near s)
    (hd : N d ≤ 4*10^9) (hu : N u ≤ 4*10^9) (hw : N w ≤ 4*10^9)
    (hv : N v ≤ 4*10^9) : N (r.residual d u w v - s.residual d u w v) ≤ 24*10^9*tol := by
  rw [show r.residual d u w v - s.residual d u w v =
      (r.lead-s.lead) • d - (r.pole-s.pole) • K w - (r.turn-s.turn) • J u +
        (r.drag-s.drag) • D u - (r.force-s.force) • J v by
      unfold residual; simp only [sub_smul]; abel]
  have h₀ : 0 ≤ tol := by unfold tol; positivity
  have he {t b : ℝ} {a : Vec} (ht : |t| ≤ tol) (h : N a ≤ b) :
      N (t • a) ≤ tol*b := by
    rw [N_smul]
    exact mul_le_mul ht h (N_nonneg _) h₀
  apply (N_sub ..).trans
  refine le_trans (add_le_add ((N_triangle ..).trans (add_le_add ((N_sub ..).trans
    (add_le_add ((N_sub ..).trans (add_le_add (he h.lead hd)
      (he h.pole ((N_K w).trans (mul_le_mul_of_nonneg_left hw (by norm_num))))))
      (he h.turn ((N_J u).trans_le hu)))) (he h.drag ((N_D u).trans hu))))
    (he h.force ((N_J v).trans_le hv))) ?_
  ring_nf
  exact le_rfl

theorem Gauge.certified {z : Gauge ℤ} {n : ℕ} {x : ℝ}
    {p q : Pack.Path} {P Q : Pack.Field}
    (hη : 0 < η) (hτ : 0 < τ) (ha : 0 ≤ a)
    (hy : y ∈ Ioo (0:ℝ) 1) (hk : K (P.val x 0) = 0)
    (h : (physicalGauge β ξ η a τ y).Near r) (hz : z.Rep n x y r)
    (hp : Thin p n P) (hq : Thin q n Q) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hc : z.check n p q) :
    N (P.diff.val x y - (coreRhs (coreRate β η a τ y) β η y (P.val x y) +
      ξ • J (Q.val x y))) ≤ 1/10^15 := by
  have hv : |y| ≤ 1 := by rw [abs_of_pos hy.1]; exact hy.2.le
  have he := h.error (hp.derivBound hn hx hv) (hp.bounded hn hx hv)
    (hp.cutBound hn hx hv) (hq.bounded hn hx hv)
  have he' := hz.error hp hq hn hx hv hc
  have hi := (N_triangle ..).trans (add_le_add he he')
  rw [sub_add_cancel,physical_identity hη hτ ha hy.1 (K_cut P x y hk),N_smul] at hi
  exact (le_mul_of_one_le_left (N_nonneg _)
    ((physical_lead hη hτ ha hy.1).trans (le_abs_self _))).trans
      (hi.trans (by norm_num [tol]))

end HawkingRadiation.WaveCert
