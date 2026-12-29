import HawkingRadiation.ColdWallLow

/-! # A single comparison step for the high-frequency tail -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

open ColdBox

theorem sinc_bound : 0.516 ≤ sin (13/7)/(13/7) := by
  let d := π/2-13/7
  have he : cos d = sin (13/7) := cos_pi_div_two_sub _
  have hd : |d| ≤ 0.2872 := by
    unfold d
    rw [abs_le]
    constructor <;> linarith [pi_gt_d20,pi_lt_d20]
  have hs := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [sq_abs] at hs
  have hc : 1-d^2/2 ≤ cos d := one_sub_sq_div_two_le_cos
  linarith

theorem exp_cut : exp (1.5125/0.65) ≤ 10.3 := by
  have h := (abs_le.mp (exp_bound (by norm_num : |(1.5125:ℝ)/0.65/4| ≤ 1)
    (by decide : 0 < 9))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hj : exp (1.5125/0.65/4) ≤ 1.79 := by linarith
  have hu := pow_le_pow_left₀ (exp_pos _).le hj 4
  rw [← exp_nat_mul] at hu
  norm_num at hu
  norm_num
  linarith

theorem cut_exp (ht : 0 < t) (hk : 0 < k) (hR : t < R) (hx : 0.65 ≤ k*R) :
    exp (V (thermal e t) R/k) ≤ 10.3 := by
  have hp := ht.trans hR
  refine le_trans (exp_le_exp.mpr ?_) exp_cut
  refine (div_le_div_of_nonneg_right (V_le e ht hR) hk.le).trans ?_
  field_simp
  linarith

theorem step_floor (hr : k*R = 0.65) : 0.516 ≤ stepU 0 R k 0.35 1 0 := by
  simpa only [stepU,zero_div,sub_zero,mul_zero,zero_mul,mul_one,one_mul,zero_add,add_zero,hr,
    show (0.65:ℝ)/0.35 = 13/7 by norm_num] using sinc_bound

theorem step_phase (ha : 0 < a) (haR : a ≤ R) {u : ℝ} (hu : 0.516 ≤ u) :
    1/0.35+max (0*startZ 0 R k 0.35/u) (a*startZ 0 R k 0.35/u) ≤ 8.5 := by
  have hp := ha.trans_le haR
  have hp' : 0 < u := by linarith
  rw [zero_mul,zero_div,← le_sub_iff_add_le',max_le_iff]
  refine ⟨by norm_num,?_⟩
  unfold startZ
  field_simp
  have hh := neg_le_neg (neg_one_le_cos (k*(R-0)/0.35))
  linarith only [mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_left hu hp.le,haR,ha]

theorem short_cut (ho : Outgoing P) (hw : Reflecting w a)
    (ht : 0 < t) (hk : 26 ≤ k) (ha : Wall (thermal e t) t a)
    (hx : k*a ≤ 0.65) :
    ∃ b ∈ Icc 0 (k*a*8.5), Circle (P.M a).re (P.M a).im b ((k*a)^2*92) := by
  let R := 0.65/k
  have hk₀ : 0 < k := by linarith
  have ha₀ := ht.trans ha.start
  have hR : k*R = 0.65 := by unfold R; field_simp
  have haR : a ≤ R := (le_div_iff₀ hk₀).mpr (by linarith)
  have hc : R ≤ 0.15 := (div_le_iff₀ hk₀).mpr (by linarith)
  have hg := thermal_speed e ht
  have hstep := step_floor hR
  have he := Slab.first_trace hg hk₀ le_rfl hw ha.start le_rfl ha₀.le haR (ha₀.trans_le haR)
    (by norm_num : (0:ℝ) < 0.35) (fun x hx' => ha.floor x (Icc_subset_Icc_right hc hx'))
    (by rw [sub_zero,hR]; norm_num) (lt_of_lt_of_le (by norm_num) hstep)
  have hphase := Slab.phase hg hk₀ ha.start ha₀.le le_rfl he
    (step_phase ha₀ haR hstep)
  refine ⟨_,hphase,disk_scaled ho hw ht hk₀ ha.start haR he.positive
    (by norm_num : (0:ℝ) < 0.516) (hstep.trans he.matchAt.1) (by norm_num) (.inl ?_)⟩
  apply le_trans (cut_exp ht hk₀ (ha.start.trans_le haR) hR.ge)
  rw [hR]
  norm_num

theorem long_cut (ho : Outgoing P) (hw : Reflecting w a)
    (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hx : 0.65 ≤ k*a) :
    Circle (P.M a).re (P.M a).im 0 10.3 := by
  have he := (ho.field_bound (thermal_speed e ht) hk ha).trans ((exp_le_exp.mpr
    (div_le_div_of_nonneg_right (tail_le_V e ht ha) hk.le)).trans (cut_exp ht hk ha hx))
  have hh := disk ho hw ht hk ha le_rfl
    (fun x hx' => by rw [mem_Icc.mp hx' |>.1.antisymm (mem_Icc.mp hx').2 |>.symm,hw.1]; norm_num)
    one_pos hw.1.ge (by norm_num : (0:ℝ) ≤ 10.3) (by simpa using he)
  simpa only [θ,intervalIntegral.integral_same,mul_zero] using hh

end HawkingRadiation.Uniform.ColdWall
