import HawkingRadiation.PackSignArea
import HawkingRadiation.WaveCertCases

/-! # A common certificate for the nine spectral integrals -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set MeasureTheory Real WaveCert FiniteLayer HawkingRadiation.Uniform

namespace Sample

def model : Sample → Exterior
  | .hot => inside
  | .outer => outerModel 0.002 0.056
  | .left => outerModel 0.0001 0.05675
  | .right => outerModel 0.0001 0.0568

def target (s : Sample) (ref : Bool) : Exterior :=
  if ref then Charged.exterior s.model.τ else s.model

def data (s : Sample) (ref : Bool) : Site :=
  if ref then s.site.rn else s.site

theorem valid (s : Sample) : s.site.Valid s.model := by
  cases s
  · exact hot_valid
  · exact outer_valid
  · exact left_valid
  exact right_valid

theorem target_valid (s : Sample) (ref : Bool) : (s.data ref).Valid (s.target ref) := by
  cases ref
  · exact s.valid
  exact s.valid.rn

theorem temp (s : Sample) : s.model.τ = (s.temperature:ℝ) := s.valid.temperature.symm

theorem scale (s : Sample) : horizonScale s.model = (s.temperature:ℝ)/(4*π) := by
  rw [horizonScale,s.temp]

theorem charged_scale (s : Sample) : horizonScale (s.target true) = horizonScale s.model := by
  change horizonScale (Charged.exterior s.model.τ) = _
  rw [horizonScale,Charged.temperature s.model.temperature,horizonScale]

end Sample

/-- Four ordinary powers and their four charged reference powers,
plus the signed first variation at the upper endpoint. -/
inductive TestCase where
  | power (s : Sample) (ref : Bool)
  | endpoint
  deriving DecidableEq, Repr

namespace TestCase
open Response.Endpoint

def F : TestCase → ℝ → ℝ
  | .power s ref => density (s.target ref)
  | .endpoint => spectral

def t : TestCase → ℝ
  | .power s ref => horizonScale (s.target ref)
  | .endpoint => scale

def ε : TestCase → ℝ
  | .power _ _ => perPower
  | .endpoint => perResponse

def δ : TestCase → ℝ
  | .power _ _ => flatPower
  | .endpoint => flatResponse

theorem positive (d : TestCase) : 0 < d.t := by
  cases d
  · exact horizonScale_pos _
  exact Response.Endpoint.scale_pos

def bin : TestCase → ℕ → Bin
  | .power s _ => s.bin
  | .endpoint => endpointBin

def count : TestCase → ℕ
  | .power s _ => s.count
  | .endpoint => 32

end TestCase

def amount (f : Bin) (A B : ℤ) := (f.b-f.a)*Mean.total 0 (A*B) 384

def Claim (d : TestCase) (i j z : ℤ) : Prop :=
  Total d.F d.t d.ε d.δ i j ((z:ℚ)/2^288)

theorem Claim.add (d : TestCase) (i j l a b : ℤ) (h : Claim d i j a) (g : Claim d j l b) :
    Claim d i l (a+b) := by
  unfold Claim at *
  rw [Int.cast_add,add_div]
  exact h.add g d.positive

def powerCheck (s : Sample) (ref : Bool) (f : Bin) (n : ℕ) (c u : State) (A B z : ℤ) :=
  ordinaryTest (s.data ref) f n c u A B && amount f A B == z

def signCheck (f : Bin) (c t y u : State) (a A B z : ℤ) :=
  endpointTest f c t y u a A B && amount f A B == z

theorem Claim.power (s : Sample) (ref : Bool) (f : Bin) (n : ℕ)
    (c u : State) (A B z : ℤ) (h : Shot (s.data ref) f n c u)
    (hc : powerCheck s ref f n c u A B z) : Claim (.power s ref) f.a f.b z := by
  simp only [powerCheck,Bool.and_eq_true,beq_iff_eq] at hc
  have ht := (ordinaryArea (s.target_valid ref) h hc.1).total
  rw [Bin.mass_avg] at ht
  rw [← hc.2]
  exact ht

theorem Claim.endpoint (f : Bin) (n : ℕ) (c t y u : State) (a A B z : ℤ)
    (h : Schwarzschild.Shot f n c t y u) (hc : signCheck f c t y u a A B z) :
    Claim .endpoint f.a f.b z := by
  simp only [signCheck,Bool.and_eq_true,beq_iff_eq] at hc
  have ht := (endpointArea h hc.1).total
  rw [Bin.mass_avg] at ht
  rw [← hc.2]
  exact ht

/-- A proof-carrying integer sum for a contiguous interval. -/
structure Segment (d : TestCase) (i j : ℤ) where
  total : ℤ
  certified : Claim d i j total

def Segment.append {d : TestCase} {i j k : ℤ} (a : Segment d i j) (b : Segment d j k) :
    Segment d i k :=
  ⟨a.total + b.total,Claim.add d i j k _ _ a.certified b.certified⟩

end HawkingRadiation.Pack
