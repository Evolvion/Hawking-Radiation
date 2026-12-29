import HawkingRadiation.PackTotal
import HawkingRadiation.PackShot
import HawkingRadiation.SignShot

/-! # The frequency partition for the five comparisons

Frequencies here are physical, in inverse horizon radii. There are two
bins per octave. A final truncated interval covers the cutoff. The overlap
and the endpoints are checked independently when the integrals are added. -/

namespace HawkingRadiation.Pack

inductive Sample where
  | hot
  | outer
  | left
  | right
  deriving DecidableEq, Repr

namespace Sample
open WaveCert

def site : Sample → Site
  | .hot => hotSite
  | .outer => outerSite
  | .left => leftSite
  | .right => rightSite

def cutoff : Sample → ℕ
  | .hot => 32
  | _ => 36

def count : Sample → ℕ
  | .hot => 45
  | _ => 37

def temperature (s : Sample) := s.site.charges.τ

def orders (f : Bin) : ℕ × ℕ :=
  if Mesh.top f ≤ 1/32 then (64,50)
  else if Mesh.top f ≤ 1/4 then (72,54)
  else if Mesh.top f ≤ 1 then (78,54)
  else (90,56)

def path (s : Sample) (ref : Bool) (f : Bin) : Route :=
  let (n,m) := orders f
  route (if ref then s.site.rn else s.site) f n m 0

end Sample

namespace Partition

def point (start i : ℕ) : ℤ := (2:ℤ)^(start-1+i/2)*(2+i%2:ℕ)
def cell (start : ℕ) (upper : ℤ) (i : ℕ) : Bin :=
  ⟨point start i,min upper (point start (i+1))⟩

end Partition

def Sample.bin (s : Sample) := Partition.cell 43 (Bin.topIndex s.temperature s.cutoff)
def endpointBin := Partition.cell 50 (Bin.topIndex 1 42)

end HawkingRadiation.Pack
