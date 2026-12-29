import HawkingRadiation.TotalSpectrum
import HawkingRadiation.FixedEqualityMeasure

/-! # Necessary limits of the horizon and the mass at infinity -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open HawkingRadiation.Uniform

def horizonPairs : Set (ℝ × ℝ) :=
  {z | (z.1 ∈ Ioc 0 AStar ∧ z.2 = 1/2) ∨ (z.1 = 0 ∧ z.2 ∈ Icc 0 (1/2))}

theorem Exterior.temperature_identity (e : Exterior) :
    e.A 1*(1-2*e.E 1) = e.τ := by
  rw [Exterior.τ,e.regular]; ring

theorem Exterior.horizon_density (e : Exterior) : e.E 1 ∈ Ico (0:ℝ) (1/2) := by
  have hh := e.nondegenerate
  rw [e.regular] at hh
  exact ⟨e.E_nonneg le_rfl,by linarith⟩

namespace Cold

variable {e : ℕ → Exterior} (h : Cold e)
  (he : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar))
include h he

theorem horizon_limits {a d : ℝ} (ha : Tendsto (fun n => (e n).A 1) atTop (𝓝 a))
    (hd : Tendsto (fun n => (e n).E 1) atTop (𝓝 d)) : (a,d) ∈ horizonPairs := by
  have hu := (h.rigidity (h.spherical_of_total he)).1.fixed
  have hl : 0 ≤ a := ge_of_tendsto ha (.of_forall fun _ => (Exterior.A_pos _ le_rfl).le)
  have hb : a ≤ AStar := le_of_tendsto_of_tendsto ha hu
    (.of_forall fun n => (e n).lapse_mono (by simp) (by norm_num) (by norm_num))
  have hz : a*(1-2*d) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (ha.mul ((hd.const_mul 2).const_sub 1)) h ?_
    exact .of_forall fun n => (e n).temperature_identity
  rcases hl.eq_or_lt with h₀|h₀
  · exact Or.inr ⟨h₀.symm,ge_of_tendsto hd (.of_forall fun n => (e n).horizon_density.1),
      le_of_tendsto hd (.of_forall fun n => (e n).horizon_density.2.le)⟩
  exact Or.inl ⟨⟨h₀,hb⟩,by dsimp only; linarith [(mul_eq_zero.mp hz).resolve_left h₀.ne']⟩

theorem physical_mass_anchor :
    Tendsto (fun n => (e n).M 6) atTop (𝓝 muStar) := by
  have hh := (h.fixed_geometry (h.spherical_of_total he) (a:=6) (b:=6) (by norm_num)).2.1
  have ht := hh.tendsto_at (x:=6) (by simp)
  have hr := (Fixed.radius_mem (left_mem_Icc.mpr (by norm_num))).2
  rwa [(Fixed.tail hr.le).2.1] at ht

theorem mass_through_thermal {R : ℕ → ℝ} {B : ℝ} (hb : 0 < B)
    (hr : ∀ᶠ n in atTop, 6 ≤ R n ∧ horizonScale (e n)*R n ≤ B) :
    Tendsto (fun n => (e n).M (R n)) atTop (𝓝 muStar) := by
  have hm := (h.rigidity (h.spherical_of_total he)).2.1 B hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h.physical_mass_anchor he) hm
  · filter_upwards [hr] with n hn
    exact (e n).mass_mono (by norm_num) (by simp; linarith [hn.1]) hn.1
  filter_upwards [hr] with n hn
  have hp : 1 ≤ R n := by linarith [hn.1]
  have hu := (le_div_iff₀ (horizonScale_pos (e n))).mpr
    (show R n*horizonScale (e n) ≤ B by rw [mul_comm]; exact hn.2)
  exact ((e n).M_le_Mg hp).trans ((e n).optical_mass_mono hp (hp.trans hu) hu)

theorem adm_lower {m : ℕ → ℝ} (hm : ∀ n, Tendsto (e n).M atTop (𝓝 (m n))) :
    Lower m muStar := by
  apply (Lower.of_tendsto (h.physical_mass_anchor he)).mono
  filter_upwards with n
  apply ge_of_tendsto (hm n)
  filter_upwards [eventually_ge_atTop 6] with r hr
  exact (e n).mass_mono (by norm_num) (by simp; linarith) hr

end Cold
end HawkingRadiation
