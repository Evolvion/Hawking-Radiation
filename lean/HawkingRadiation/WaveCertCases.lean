import HawkingRadiation.WaveCertGeometry

/-! # Instantiating the four smooth and four charged comparisons -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack HawkingRadiation.Uniform

open FiniteLayer

theorem hot_valid : hotSite.Valid inside := by
  apply Site.smooth (H := 20000) (lo := 1.00005) (hi := 1.00015)
    ProfileCert.Hot.aligned ProfileCert.Hot.certified
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [ProfileCert.Hot.plan,ProfileCert.Hot.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]
  · norm_num [ProfileCert.Hot.plan,ProfileCert.Hot.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]

theorem outer_valid : outerSite.Valid (outerModel 0.002 0.056) := by
  rw [outer_eq (by norm_num) (by norm_num)]
  apply Site.smooth (H := 100000) (lo := 6.35) (hi := 6.45)
    ProfileCert.Outer.aligned ProfileCert.Outer.certified
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [ProfileCert.Outer.plan,ProfileCert.Outer.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]
  · norm_num [ProfileCert.Outer.plan,ProfileCert.Outer.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]

theorem left_valid : leftSite.Valid (outerModel 0.0001 0.05675) := by
  rw [outer_eq (by norm_num) (by norm_num)]
  apply Site.smooth (H := 100000) (lo := 6.35) (hi := 6.45)
    ProfileCert.Left.aligned ProfileCert.Left.certified
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [ProfileCert.Left.plan,ProfileCert.Left.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]
  · norm_num [ProfileCert.Left.plan,ProfileCert.Left.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]

theorem right_valid : rightSite.Valid (outerModel 0.0001 0.0568) := by
  rw [outer_eq (by norm_num) (by norm_num)]
  apply Site.smooth (H := 100000) (lo := 6.35) (hi := 6.45)
    ProfileCert.Right.aligned ProfileCert.Right.certified
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num [ProfileCert.Right.plan,ProfileCert.Right.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]
  · norm_num [ProfileCert.Right.plan,ProfileCert.Right.parameters,ProfileCert.Box.real,
      ProfileCert.unit,ProfileCert.D,ProfileCert.S]

end HawkingRadiation.WaveCert
