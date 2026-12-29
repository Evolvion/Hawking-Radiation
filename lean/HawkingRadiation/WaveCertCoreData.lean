import HawkingRadiation.WaveCertCoreLaw

/-! # Rational core coefficients and their fixed-point stamps -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

open Pack.Scalar

structure CoreData where
  h : ℚ
  t : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ

def CoreData.lead (r : CoreData) : Series := [(1,0),(r.h+r.t,0),(r.h*r.t,0)]

def CoreData.pole (r : CoreData) : Series :=
  [(r.c,r.d),((r.h+r.t)*r.c,(r.h+r.t)*r.d),(r.h*r.t*r.c,r.h*r.t*r.d)]

def CoreData.turn (r : CoreData) : Series :=
  [((2*r.h-r.t)*r.c,(2*r.h-r.t)*r.d),
   ((3*r.h^2-r.h*r.t)*r.c,(3*r.h^2-r.h*r.t)*r.d),
   (r.h^3*r.c,r.h^3*r.d)]

def CoreData.drag (r : CoreData) : Series := [(2*r.h,0),(2*r.h*r.t,0)]

def CoreData.force (r : CoreData) : Series :=
  [(r.e,r.f),((r.h+r.t)*r.e,(r.h+r.t)*r.f),(r.h*r.t*r.e,r.h*r.t*r.f)]

def CoreData.fit (r : CoreData) :=
  rateFit (coefficients r.lead) && rateFit (coefficients r.pole) &&
    rateFit (coefficients r.turn) && rateFit (coefficients r.drag) &&
    rateFit (coefficients r.force)

def CoreData.packed (r : CoreData) (n : ℕ) : Gauge ℤ :=
  ⟨rateCode n (coefficients r.lead),rateCode n (coefficients r.pole),
   rateCode n (coefficients r.turn),rateCode n (coefficients r.drag),
   rateCode n (coefficients r.force)⟩

def CoreData.real (r : CoreData) (x y : ℝ) : Gauge ℝ :=
  coreGauge (r.c+x*r.d) (r.e+x*r.f) r.h r.t y

variable {r : CoreData} {n : ℕ} {x y β ξ η a τ : ℝ}

theorem CoreData.series (r : CoreData) (x y : ℝ) :
    (r.real x y).lead = val x y r.lead ∧
    (r.real x y).pole = val x y r.pole ∧
    (r.real x y).turn = val x y r.turn ∧
    (r.real x y).drag = val x y r.drag ∧
    (r.real x y).force = val x y r.force := by
  simp only [real,coreGauge,lead,pole,turn,drag,force,val]
  push_cast
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

structure Gauge.Within (p q : Gauge ℝ) (ε : ℝ) : Prop where
  lead : |p.lead-q.lead| ≤ ε
  pole : |p.pole-q.pole| ≤ ε
  turn : |p.turn-q.turn| ≤ ε
  drag : |p.drag-q.drag| ≤ ε
  force : |p.force-q.force| ≤ ε

theorem single_factor {p : Series} (h : rateFit (coefficients p)) (n : ℕ)
    (hx : |x| ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ b, Factor n x y (rateCode n (coefficients p)) b ∧ |val x y p-b| ≤ E := by
  obtain ⟨s,hs,he,hb⟩ := Scalar.rep h n hx
  exact ⟨_,⟨s,hs,he,rfl⟩,by rw [abs_sub_comm]; exact hb y hy⟩

theorem CoreData.factors (h : r.fit) (n : ℕ) (hx : |x| ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ s, (r.packed n).Rep n x y s ∧ (r.real x y).Within s E := by
  simp only [fit,Bool.and_eq_true] at h
  obtain ⟨A,hA,h₁⟩ := single_factor h.1.1.1.1 n hx hy
  obtain ⟨B,hB,h₂⟩ := single_factor h.1.1.1.2 n hx hy
  obtain ⟨C,hC,h₃⟩ := single_factor h.1.1.2 n hx hy
  obtain ⟨D,hD,h₄⟩ := single_factor h.1.2 n hx hy
  obtain ⟨F,hF,h₅⟩ := single_factor h.2 n hx hy
  obtain ⟨ea,eb,ec,ed,ef⟩ := r.series x y
  rw [← ea] at h₁
  rw [← eb] at h₂
  rw [← ec] at h₃
  rw [← ed] at h₄
  rw [← ef] at h₅
  exact ⟨⟨A,B,C,D,F⟩,⟨hA,hB,hC,hD,hF⟩,h₁,h₂,h₃,h₄,h₅⟩


structure CoreData.Accurate (r : CoreData) (x β ξ η a τ : ℝ) : Prop where
  hη : 1 ≤ η
  hτ : 0 < τ
  ha : 0 ≤ a
  radius : 1/η = (r.h:ℝ)
  metric : |a/(τ*η)-r.t| ≤ E
  pole : (r.c:ℝ)+x*r.d = β
  force : (r.e:ℝ)+x*r.f = ξ
  betaBound : |β| ≤ 8
  sourceBound : |ξ| ≤ 8

theorem CoreData.Accurate.variation (h : r.Accurate x β ξ η a τ) (hy : |y| ≤ 1) :
    (physicalGauge β ξ η a τ y).Within (r.real x y) (16*E) := by
  let d := a/(τ*η) - r.t
  have hd : |d| ≤ E := h.metric
  have he : 0 ≤ E := by norm_num [E]
  have hr : |(r.h:ℝ)| ≤ 1 := by
    rw [← h.radius,abs_of_nonneg (by have := h.hη; positivity)]
    exact one_div_le_one_div_of_le zero_lt_one h.hη |>.trans_eq (one_div_one)
  have hc : |(r.h:ℝ)*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hr hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hb : |(1+(r.h:ℝ)*y)*d| ≤ 2*E := by
    rw [abs_mul]
    have hi : |1+(r.h:ℝ)*y| ≤ 2 :=
      (abs_add_le ..).trans ((add_le_add (le_of_eq abs_one) hc).trans_eq (by norm_num))
    exact mul_le_mul hi hd (abs_nonneg _) (by norm_num)
  have hp : |(1+(r.h:ℝ)*y)*d*y| ≤ 2*E := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hb
  have hu : |(1+(r.h:ℝ)*y)*d*y| ≤ 16*E := hp.trans (by linarith)
  have hm : |2*((r.h:ℝ)*y)*d| ≤ 16*E := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) hd
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have prod {t z : ℝ} (ht : |t| ≤ 8) (hz : |z| ≤ 2*E) : |t*z| ≤ 16*E := by
    rw [abs_mul]
    exact (mul_le_mul ht hz (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold physicalGauge real
  rw [h.radius,h.pole,h.force]
  constructor
  · convert hu using 2; unfold coreGauge d; ring
  · convert prod h.betaBound hp using 2; unfold coreGauge d; ring
  · convert prod h.betaBound (show |-(1+(r.h:ℝ)*y)*d| ≤ 2*E by
      rwa [neg_mul,abs_neg]) using 2
    unfold coreGauge d
    ring
  · convert hm using 2; unfold coreGauge d; ring
  · convert prod h.sourceBound hp using 2; unfold coreGauge d; ring



theorem Gauge.Within.near {p q r : Gauge ℝ} (h : p.Within q (16*E)) (k : q.Within r E) :
    p.Near r := by
  have hh {a b c : ℝ} (ha : |a-b| ≤ 16*E) (hb : |b-c| ≤ E) : |a-c| ≤ tol :=
    (abs_sub_le ..).trans ((add_le_add ha hb).trans (by norm_num [E,tol]))
  exact ⟨hh h.lead k.lead,hh h.pole k.pole,hh h.turn k.turn,hh h.drag k.drag,hh h.force k.force⟩

theorem CoreData.Accurate.residual {p q : Pack.Path} {P Q : Pack.Field}
    (h : r.Accurate x β ξ η a τ) (hfit : r.fit) (hp : Thin p n P) (hq : Thin q n Q)
    (hk : K (P.val x 0) = 0) (hn : n ≤ 128) (hx : |x| ≤ 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (hc : (r.packed n).check n p q) :
    N (P.diff.val x y - (coreRhs (coreRate β η a τ y) β η y (P.val x y) +
      ξ • J (Q.val x y))) ≤ 1/10^15 := by
  obtain ⟨_,hs,he⟩ := factors hfit n hx (Ioo_subset_Icc_self hy)
  have hg := h.variation (show |y| ≤ 1 by rw [abs_of_pos hy.1]; exact hy.2.le)
  exact Gauge.certified (zero_lt_one.trans_le h.hη) h.hτ h.ha hy hk
    (hg.near he) hs hp hq hn hx hc

def coreData (f : Bin) (η A τ : ℚ) (σ : ℚ := 0) : CoreData :=
  ⟨1/η,A/(τ*η),f.center/τ,f.delta/τ,σ*f.center,σ*f.delta⟩

theorem core_accurate {f : Bin} {H A T σ : ℚ}
    (hη : 1 ≤ (H:ℝ)) (hτ : 0 < (T:ℝ)) (ht : 1 ≤ (T:ℝ)*H)
    (ha : 0 ≤ a) (hA : |a-A| ≤ 1/10^30)
    (hb : |f.freq x/T| ≤ 8) (hs : |(σ:ℝ)*f.freq x| ≤ 8) :
    (coreData f H A T σ).Accurate x (f.freq x/T) (σ*f.freq x) H a T := by
  refine ⟨hη,hτ,ha,?_,?_,?_,?_,hb,hs⟩
  · simp [coreData]
  · have hp := zero_lt_one.trans_le ht
    simp only [coreData,Rat.cast_div,Rat.cast_mul]
    rw [← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hA.trans (le_mul_of_one_le_right (by norm_num [E]) ht)
  · simp only [coreData,Bin.freq,Rat.cast_div]; ring
  · simp only [coreData,Bin.freq,Rat.cast_mul]; ring

end HawkingRadiation.WaveCert
