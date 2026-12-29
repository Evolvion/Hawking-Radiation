import HawkingRadiation.OutgoingTravel

/-! # Disk estimates before and after the geometric rate -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall.Window
open HawkingRadiation.Uniform Density Transfer

variable {e : Exterior} {t ρ k C δ π₀ : ℝ} {w : Wave (thermal e t) k (Ioi t)}
  {P : Solution (thermal e t) k (Ioi t)}

theorem centre (h : Window e t ρ) (ho : Outgoing P) (hw : Reflecting w (t*ρ))
    (hk : 0 < k) (hi : k ∈ Inner.band 2 t) :
    |(P.M (t*ρ)).re/ρ^2-k*t*offset ρ| ≤ (diskC+12)*k^2*t^2 + k*t*tolerance e t ρ ∧
    -diskC*k^2*t^2 ≤ (P.M (t*ρ)).re/ρ^2 := by
  let b := (1/2:ℝ)/k
  have ht := h.positive
  have hg := thermal_speed e ht
  have hρ := h.pos
  have hh : (0:ℝ) < 1/2 := by norm_num
  have ha : t*ρ ≤ b := (le_div_iff₀ hk).mpr (by linarith only [h.band_top hi])
  have hb : b ≤ reach t := h.limit_radius hi.1 hk
  have he : k*b = 1/2 := mul_div_cancel₀ _ hk.ne'
  have hf (x : ℝ) (hx : x ∈ Icc (t*ρ) b) := h.floor ⟨hx.1,hx.2.trans hb⟩
  have hu := ho.disk_at_cut hw hg hk h.above ha hh hf he
  rw [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,sub_zero] at hu
  have hd := diskC_pos
  have hl : |(P.M (t*ρ)).re/ρ^2-Transfer.θ w (t*ρ) b/ρ^2| ≤ diskC*k^2*t^2 := by
    rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hρ),div_le_iff₀ (sq_pos_of_pos hρ)]
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [sq]
    exact (le_add_of_nonneg_right (mul_self_nonneg _)).trans (hu.trans_eq (by unfold diskC; ring))
  constructor
  · have hx := abs_sub_le ((P.M (t*ρ)).re/ρ^2) (Transfer.θ w (t*ρ) b/ρ^2) (k*t*offset ρ)
    linarith only [hx,hl,h.phase hw hk ha hb he]
  have hx := hw.θ_bounds hg hk h.above ha hh hf he.le
  linarith only [(abs_le.mp hl).1,div_nonneg hx.1 (sq_nonneg ρ)]

def bound (ρ : ℝ) := max (max (diskC+12) (densityC ρ)) (max (tinyC ρ) 100)

theorem bound_large (ρ : ℝ) : 100 ≤ bound ρ :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem disk (h : Window e t ρ) (ho : Outgoing P) (hw : Reflecting w (t*ρ))
    (hk : 0 < k) (hd : tolerance e t ρ + |offset ρ-π₀| ≤ δ) (hc : bound ρ ≤ C) :
    Inner.Disk t ρ π₀ k (P.N (t*ρ)) 2 C δ (P.M (t*ρ)) ∧
      (k ∈ Inner.band 2 t → -C*k^2*t^2 ≤ (P.M (t*ρ)).re/ρ^2) := by
  have ht := h.positive
  have hb := max_le_iff.mp hc
  have h₁ := (max_le_iff.mp hb.1).1
  have h₂ := (max_le_iff.mp hb.1).2
  have h₃ := (max_le_iff.mp hb.2).1
  constructor
  · refine ⟨fun hi => (h.bounded ho hw hk hi).trans (by linarith),?_,?_,?_⟩
    · intro hi
      have he : actual e t ρ k = P.N (t*ρ) := canonical h.data.speed ht.le h.above hk ho
      rw [← he]
      exact (h.density_bound hk hi).trans (by gcongr)
    · intro hi
      have hv := abs_sub_le ((P.M (t*ρ)).re/ρ^2) (k*t*offset ρ) (k*t*π₀)
      rw [← mul_sub (k*t),abs_mul,abs_of_pos (mul_pos hk ht)] at hv
      linarith only [hv,(h.centre ho hw hk hi).1,mul_le_mul_of_nonneg_left hd (mul_pos hk ht).le,
        mul_le_mul_of_nonneg_right h₁ (show 0 ≤ k^2*t^2 by positivity)]
    · intro hi
      exact (h.tiny ho hw hk hi.le).trans (by gcongr)
  intro hi
  refine le_trans ?_ (h.centre ho hw hk hi).2
  gcongr
  linarith

end HawkingRadiation.FixedWall.Window
