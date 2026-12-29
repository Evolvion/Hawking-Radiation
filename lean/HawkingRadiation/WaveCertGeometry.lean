import HawkingRadiation.WaveCertRoute

/-! # Geometry conditions for a physical spectrum -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack HawkingRadiation.Uniform

/-- Only one of the two kinds of layer is present. For the charged
comparison the two ends of the empty mesh coincide. -/
def Site.Layer (s : Site) (e : Exterior) : Prop :=
  (s.panels = [] ∧ s.lo = s.hi) ∨
    ∃ (p : ProfileCert.Plan) (a : FiniteLayer.Data), p.Certified a ∧
      e = a.model ∧ s.panels = p.panels ∧ (s.lo:ℝ) = a.lo ∧ (s.hi:ℝ) = a.R

structure Site.Valid (s : Site) (e : Exterior) : Prop where
  temperature : (s.charges.τ:ℝ) = e.τ
  height : 1 ≤ (s.H:ℝ)
  product : 1 ≤ (s.charges.τ:ℝ)*s.H
  wall : 1 < (s.hi:ℝ)
  core : ∃ a : ℝ, 0 < a ∧ |a-s.charges.a| ≤ 1/10^30 ∧
    ∀ r : ℝ, 1 < r → r ≤ s.lo → e.g r = (r-1)*(a*(r-1)+s.charges.τ)/r^2
  inner : ∀ r : ℝ, 1 < r → r ≤ s.lo → s.charges.core.Accurate e.g r
  tail : ∃ μ ν : ℝ, |μ| ≤ 8 ∧ |ν| ≤ 8 ∧ |μ-s.charges.μ| ≤ 1/10^30 ∧
    |ν-s.charges.ν| ≤ 1/10^30 ∧ ∀ r : ℝ, s.hi ≤ r → e.g r = 1-μ/r+ν/r^2
  outer : ∀ r : ℝ, 1 < r → s.hi ≤ r → s.charges.tail.Accurate e.g r
  layer : s.Layer e

variable {s : Site} {e : Exterior}

theorem Site.Valid.temp_pos (h : s.Valid e) : 0 < (s.charges.τ:ℝ) := by
  rw [h.temperature]
  exact e.temperature.1

theorem Site.smooth {d : ProfileCert.ChargeData} {p : ProfileCert.Plan} {u : FiniteLayer.Data}
    {H lo hi : ℚ} (h : d.Aligned p) (hp : p.Certified u)
    (hH : 1 ≤ H) (hT : 1 ≤ d.τ*H) (hμ : |d.μ| ≤ 4) (hν : |d.ν| ≤ 4)
    (hl : (lo:ℝ) = p.b.real.c-p.b.real.d) (hu : (hi:ℝ) = p.b.real.c+p.b.real.d) :
    Site.Valid ⟨d,H,lo,hi,p.panels⟩ u.model := by
  have he := hp.setup
  have hl' := hl.trans he.lo.symm
  have hu' := hu.trans he.hi.symm
  have ht : (d.τ:ℝ) = u.model.τ := by
    rw [h.τ,u.physical.2.2,FiniteLayer.Data.temp,he.charge]
    have := u.apos
    field_simp
    ring
  refine ⟨ht,by exact_mod_cast hH,by exact_mod_cast hT,?_,?_,?_,?_,?_,?_⟩
  · exact (u.lo_gt.trans u.ordered).trans_eq hu'.symm
  · refine ⟨u.a,u.apos,?_,?_⟩
    · change |u.a-d.a| ≤ _
      rw [h.a]
      exact hp.ends.a
    intro r hr hr'
    have h₁ : r ≤ u.lo := hr'.trans_eq hl'
    have hr₀ := zero_lt_one.trans hr
    have := u.apos
    change u.model.g r = (r-1)*(u.a*(r-1)+(d.τ:ℝ))/r^2
    rw [ProfileCert.core_exact u ⟨hr.le,h₁⟩,he.charge,h.τ]
    field_simp
    ring
  · exact fun _ hr hr' => h.core_accurate hp hr (hr'.trans_eq hl')
  · have m : |ProfileCert.tailMass u-d.μ| ≤ 1/10^30 := by rw [h.μ]; exact hp.ends.μ
    have n : |u.profile u.R-d.ν| ≤ 1/10^30 := by rw [h.ν]; exact hp.ends.ν
    have small {v : ℝ} {a : ℚ} (hv : |v-a| ≤ 1/10^30) (ha : |a| ≤ 4) : |v| ≤ 8 := by
      have ha' : |(a:ℝ)| ≤ 4 := by exact_mod_cast ha
      rw [← sub_add_cancel v (a:ℝ)]
      exact (abs_add_le ..).trans ((add_le_add hv ha').trans (by norm_num))
    exact ⟨_,_,small m hμ,small n hν,m,n,fun r hr =>
      ProfileCert.tail_exact u (hu'.symm.trans_le hr)⟩
  · exact fun _ _ hr => h.tail_accurate hp (hu'.symm.trans_le hr)
  exact Or.inr ⟨p,u,hp,rfl,rfl,hl',hu'⟩


theorem charged_formula (e : Exterior) (r : ℝ) :
    (Charged.exterior e.τ).g r = (1-1/r)*(1-(1-e.τ)/r) := by
  rw [Charged.exterior_eq e.temperature,Exterior.g]
  exact one_mul _

theorem Site.Valid.rn (h : s.Valid e) : s.rn.Valid (Charged.exterior e.τ) := by
  have hc : ∀ r : ℝ, 1 < r →
      (Charged.exterior e.τ).g r = (r-1)*(1*(r-1)+(s.charges.τ:ℝ))/r^2 := by
    intro r hr
    have := zero_lt_one.trans hr
    rw [charged_formula,h.temperature]
    field_simp
    ring
  have hf : ∀ r : ℝ, 1 < r →
      (Charged.exterior e.τ).g r = 1-(2-e.τ)/r+(1-e.τ)/r^2 := by
    intro r hr
    have := zero_lt_one.trans hr
    rw [charged_formula]
    field_simp
    ring
  have hs : ∀ r : ℝ, 1 < r → (Charged.exterior e.τ).g r ≠ 0 :=
    fun r hr => ((Charged.exterior e.τ).speed_bounds hr).1.ne'
  have hu : 1 < (s.rn.hi:ℝ) := by
    have hp := zero_lt_one.trans_le h.height
    simp only [Site.rn,Rat.cast_add,Rat.cast_one,Rat.cast_div]
    exact lt_add_of_pos_right _ (by positivity)
  have he := e.temperature
  refine ⟨?_,h.height,h.product,hu,?_,?_,?_,?_,Or.inl ⟨rfl,rfl⟩⟩
  · rw [Charged.temperature e.temperature]
    exact h.temperature
  · exact ⟨1,zero_lt_one,by simp [Site.rn],fun r hr _ => hc r hr⟩
  · intro r hr _
    have ht : s.rn.charges.core.speed r = (Charged.exterior e.τ).g r := by
      rw [ProfileCert.ChargeData.core_speed,hc r hr]
      simp only [Site.rn,Rat.cast_one]
    rw [Pack.Charge.Accurate,ht,div_self (hs r hr),sub_self,abs_zero]
    norm_num
  · refine ⟨2-e.τ,1-e.τ,?_,?_,?_,?_,fun r hr => hf r (hu.trans_le hr)⟩
    · rw [abs_le]
      constructor <;> linarith only [he.1,he.2]
    · rw [abs_le]
      constructor <;> linarith only [he.1,he.2]
    · norm_num [Site.rn,h.temperature]
    · norm_num [Site.rn,h.temperature]
  · intro r hr _
    have ht : s.rn.charges.tail.speed r = (Charged.exterior e.τ).g r := by
      have := zero_lt_one.trans hr
      rw [hf r hr]
      simp only [Site.rn,ProfileCert.ChargeData.tail,Charge.tail,Charge.speed]
      push_cast
      rw [h.temperature]
      field_simp
      ring
    rw [Pack.Charge.Accurate,ht,div_self (hs r hr),sub_self,abs_zero]
    norm_num

end HawkingRadiation.WaveCert
