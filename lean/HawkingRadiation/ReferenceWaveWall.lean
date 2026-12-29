import HawkingRadiation.ReferenceWaveOrbit
import HawkingRadiation.ImpedanceWall
import HawkingRadiation.HotPhysicalExterior

/-! # Exact matching to a reflecting Schwarzschild wall

A real reflecting solution determines the wall density by its energy
at infinity. Uniqueness on the common half-line therefore identifies
the physical wall density with the Schwarzschild one. No comparison
or uniform limit through the matter region is required.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open Transfer HawkingRadiation.Uniform

variable {e : Exterior} {t α δ μ k r : ℝ} {D N : ℝ → ℝ}

theorem wall_eq {g j : ℝ → ℝ} {a m : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m)
    (ht' : t < a) (hm' : m < a) (he : ∀ r, a ≤ r → g r = j r)
    {w : Wave g k (Ioi t)} {v : Wave j k (Ioi m)}
    {P : Solution g k (Ioi t)} {Z : Solution j k (Ioi m)}
    (hw : Reflecting w a) (hv : Reflecting v a) (ho : Outgoing P) (hz : Outgoing Z) :
    P.N a = Z.N a := by
  let w' : Wave g k (Ici a) := ⟨w.u,w.v,
    fun {_} hr => w.du (ht'.trans_le hr),fun {_} hr => w.dflux (ht'.trans_le hr)⟩
  let v' : Wave g k (Ici a) := ⟨v.u,v.v,fun {x} hx => by
    rw [he x hx]
    exact v.du (hm'.trans_le hx),fun {x} hx => by
    rw [he x hx]
    exact v.dflux (hm'.trans_le hx)⟩
  have hh : Tendsto (fun r => k^2*v.freeEnergy r) atTop (𝓝 (P.N a)⁻¹) := by
    apply (ho.reflecting_energy hw ht ht').congr'
    filter_upwards [eventually_ge_atTop a] with r hr
    have hu : w.u r = v.u r ∧ w.v r = v.v r :=
      w'.eq_of_data v' (convex_Ici a) (Ici_subset_Ioi.mpr (ht.trans_lt ht'))
        (mem_Ici.mpr le_rfl) hr (hw.1.trans hv.1.symm) (hw.2.trans hv.2.symm)
    rw [Wave.freeEnergy, Wave.freeEnergy, Wave.Y, Wave.Y, Wave.Z, Wave.Z, he r hr,hu.1,hu.2]
  exact inv_injective (tendsto_nhds_unique hh (hz.reflecting_energy hv hm hm'))

structure AtCut (e : Exterior) (t k D N : ℝ) where
  P : Solution (thermal e t) k (Ioi t)
  Q : Solution (thermal e t) k (Ioi t)
  w : Wave (thermal e t) k (Ioi t)
  outgoing : Outgoing P
  incoming : Incoming Q
  reflect : Reflecting w (t*12)
  spectrum : P.D Q (t*12) = D
  density : P.N (t*12) = N

namespace Profile
variable (h : Profile e t α δ μ)
include h

theorem mass_eq {r : ℝ} (hr : 6 ≤ r) : e.Mg r = μ := by
  have hp : 0 < r := by linarith
  rw [Exterior.Mg,h.speed_eq hr]
  field_simp
  ring

theorem mass_pos : 0 < μ := by
  rw [← h.mass_eq (le_refl 6)]
  exact zero_lt_one.trans_le ((e.mass_ge_one (by norm_num)).trans (e.M_le_Mg (by norm_num)))

theorem gap : 6*(t*μ) ≤ t*12 := by
  linarith only [mul_le_mul_of_nonneg_left h.mass.2 h.time.le]

theorem outside : t*μ < t*12 := by linarith [h.gap,mul_pos h.time h.mass_pos]

theorem half (hr : t*12 ≤ r) : 1/2 ≤ thermal e t r := by
  have hh := (le_div_iff₀ h.time).mpr (by linarith : 12*t ≤ r)
  exact h.speed_half (by linarith : 6 ≤ r/t)

theorem exact_tail (hr : t*12 ≤ r) : thermal e t r = schwarzschild (t*μ) r := by
  have hh := (le_div_iff₀ h.time).mpr (by linarith : 12*t ≤ r)
  rw [thermal,h.speed_eq (by linarith : 6 ≤ r/t),schwarzschild,div_div_eq_mul_div]
  ring

theorem problems (hD : PhysicalSpectrum (thermal e t) t D) :
    ∃ N : ℝ → ℝ, AEStronglyMeasurable N (volume.restrict (Ioi 0)) ∧
      ∀ k, 0 < k → Nonempty (AtCut e t k (D k) (N k)) ∧
        Nonempty (WallSolution (t*μ) (t*12) k (N k)) := by
  have hm := (mul_pos h.time h.mass_pos).le
  obtain ⟨N,hn⟩ := Weyl.has_spectrum (Schwarzschild.speed hm) h.outside
  obtain ⟨_,hg⟩ := Weyl.has_spectrum (thermal_speed e h.time) h.wall
  refine ⟨N,hn.measurable,?_⟩
  intro k hk
  obtain ⟨P,Q,ho,hi,_,_,_⟩ := hD k hk
  obtain ⟨Z,hz,he⟩ := hn.waves k hk
  obtain ⟨w,hw⟩ := hg.reflect_wave k
  obtain ⟨v,hv⟩ := hn.reflect_wave k
  have hu := wall_eq h.time.le hm h.wall h.outside (fun _ hx => h.exact_tail hx) hw hv ho hz
  exact ⟨⟨P,Q,w,ho,hi,hw,(hD.eq_wave hg.speed h.time hk ho hi h.wall).symm,
    hu.trans he.symm⟩,⟨v,Z,hv,hz,he.symm⟩⟩

end Profile

theorem walls {e : ℕ → Exterior} {t δ μ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {m : ℝ}
    (h : ∀ n, Profile (e n) (t n) α (δ n) (μ n))
    (hD : ∀ n, PhysicalSpectrum (thermal (e n) (t n)) (t n) (D n))
    (ht : Tendsto t atTop (𝓝 0)) (hm : Tendsto μ atTop (𝓝 m)) :
    ∃ N, Wall t (fun n => t n*12) μ N m ∧
      ∀ n k, 0 < k → Nonempty (AtCut (e n) (t n) k (D n k) (N n k)) := by
  choose N hn hw using fun n => (h n).problems (hD n)
  refine ⟨N,⟨fun n => (h n).time,fun n => (h n).mass_pos,fun n => (h n).gap,
    ?_,?_,hm,fun n k hk => (hw n k hk).2,hn⟩,fun n k hk => (hw n k hk).1⟩
  · simpa only [zero_mul] using ht.mul_const 12
  · have hh := ht.mul_const (12^2)
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards with n
    have hp := (h n).time
    field_simp

end HawkingRadiation.ReferenceWave
