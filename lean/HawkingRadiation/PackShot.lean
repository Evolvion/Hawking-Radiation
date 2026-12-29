import HawkingRadiation.PackMesh
import HawkingRadiation.WaveCertSite

/-! # A matching certificate for one ordinary frequency interval -/

namespace HawkingRadiation.Pack
open WaveCert

/-- Only the frequency, length of the state vector, and terminal
values need to be retained when continuing with spectral arithmetic. -/
def Shot (s : Site) (f : Bin) (n : ℕ) (c u : State) : Prop :=
  ∃ r : Route, r.f = f ∧ r.n = n ∧ r.check s ∧ r.Run s c u

def endsOK (s : Site) (r : Route) (a b : State) : Bool :=
  r.check s && (r.start s).test r.n 8 && (r.finish s).test r.n 48 &&
  (r.start s).result r.n 8 == a && (r.finish s).result r.n 48 == b

def innerMove (s : Site) (r : Route) := Charge.step true s.charges.core r.f r.n
def layerMove (r : Route) := ProfileCert.Panel.apply r.n r.m r.f
def outerMove (s : Site) (r : Route) := Charge.step false s.charges.tail r.f r.n

theorem shot (s : Site) (r : Route) (a b v u c : State) (h : endsOK s r a b)
    (hi : run (innerMove s r) (1+1/s.H,a) r.core = some (s.lo,v))
    (hl : run (layerMove r) v s.panels = some u)
    (ho : run (outerMove s r) (r.R,b) r.far = some (s.hi,c)) : Shot s r.f r.n c u := by
  simp only [endsOK,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc,ha⟩,hb⟩,rfl⟩,rfl⟩ := h
  exact ⟨r,rfl,rfl,hc,v,ha,hb,hi,hl,ho⟩

def route (s : Site) (f : Bin) (n m d : ℕ) : Route :=
  ⟨f,n,d,Mesh.first f,
    Mesh.outward f s.charges.core (1+1/s.H) s.lo m,
    Mesh.inward f s.charges.tail s.hi m⟩

end HawkingRadiation.Pack
