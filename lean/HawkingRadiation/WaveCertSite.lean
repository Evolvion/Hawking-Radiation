import HawkingRadiation.WaveCertCore
import HawkingRadiation.PackMarch
import HawkingRadiation.ProfileCertWave
import HawkingRadiation.ProfileCertCharges
import HawkingRadiation.ThermalWindow

/-! # Rational meshes for the eight ordinary matching computations -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack HawkingRadiation.Uniform

/-- Geometry shared by all frequency bins of one spectrum. The layer
of a Reissner–Nordström comparison has no panels. -/
structure Site where
  charges : ProfileCert.ChargeData
  H : ℚ
  lo : ℚ
  hi : ℚ
  panels : List ProfileCert.Panel

def Site.rn (s : Site) : Site :=
  ⟨⟨1,s.charges.τ,2-s.charges.τ,1-s.charges.τ⟩,
   s.H,1+1/s.H,1+1/s.H,[]⟩

def hotSite : Site :=
  ⟨ProfileCert.Hot.charges,20000,1.00005,1.00015,
    ProfileCert.Hot.lower ++ ProfileCert.Hot.upper⟩

def outerSite : Site :=
  ⟨ProfileCert.Outer.charges,100000,6.35,6.45,
    ProfileCert.Outer.lower ++ ProfileCert.Outer.upper⟩

def leftSite : Site :=
  ⟨ProfileCert.Left.charges,100000,6.35,6.45,
    ProfileCert.Left.lower ++ ProfileCert.Left.upper⟩

def rightSite : Site :=
  ⟨ProfileCert.Right.charges,100000,6.35,6.45,
    ProfileCert.Right.lower ++ ProfileCert.Right.upper⟩

/-- R is the incoming radius of the tail propagation. Each pair
of rational radius and order is the next radial target and Taylor degree. -/
structure Route where
  f : Bin
  n : ℕ
  m : ℕ
  R : ℚ
  core : List (ℚ × ℕ)
  far : List (ℚ × ℕ)

def Route.start (r : Route) (s : Site) := coreData r.f s.H s.charges.a s.charges.τ
def Route.finish (r : Route) (s : Site) := tailData r.f r.R s.charges.μ s.charges.ν

def Route.check (r : Route) (s : Site) : Bool :=
  let l := r.f.center - |r.f.delta|
  let u := r.f.center + |r.f.delta|
  decide (0 < r.n ∧ r.n ≤ 128 ∧ 0 ≤ r.f.a ∧ r.f.a ≤ 2^66 ∧ 0 ≤ r.f.b ∧ r.f.b ≤ 2^66 ∧
    r.core.length + s.panels.length ≤ 180 ∧ r.far.length ≤ 200 ∧ 8 ≤ r.R ∧
    u ≤ 8*s.charges.τ ∧ 32 ≤ l*r.R ∧ u*r.R ≤ 50 ∧ u*s.hi ≤ 4)

def Route.Run (r : Route) (s : Site) (c u : State) : Prop :=
  ∃ v : State, (r.start s).test r.n 8 ∧ (r.finish s).test r.n 48 ∧
    run (Charge.step true s.charges.core r.f r.n)
      (1+1/s.H,(r.start s).result r.n 8) r.core = some (s.lo,v) ∧
    run (ProfileCert.Panel.apply r.n r.m r.f) v s.panels = some u ∧
    run (Charge.step false s.charges.tail r.f r.n)
      (r.R,(r.finish s).result r.n 48) r.far = some (s.hi,c)

end HawkingRadiation.WaveCert
