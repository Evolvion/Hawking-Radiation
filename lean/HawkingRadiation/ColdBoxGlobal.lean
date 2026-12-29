import HawkingRadiation.ColdBoxExclusion

/-! # The initial inner and outer floors at low temperature -/
open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox
open Transfer

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

private theorem inner_ceiling : above [] 42000 150000 650000 :=
  (above.join (M := 48750)
    (raise (by decide) (exclude (s := 96) (m := 40) (n := 223)
      (ts := [14521801668201,13996186981782,13074015177381,12666398420139,11937205217113,11302162640572,10742562585739,10015169257373,9590430155741,9025392189083])
      (by decide) (by decide +kernel)))
    (above.join (M := 55500)
    (raise (by decide) (exclude (s := 96) (m := 7) (n := 31)
      (ts := [14714893758002,14194160656401,13279014130285,12873742601229,12147352298904,11513097777035,10952767255264,10222262468760,9794523695390,9224118220135])
      (by decide) (by decide +kernel)))
    (above.join (M := 69000)
    (raise (by decide) (exclude (s := 96) (m := 5) (n := 26)
      (ts := [15007115197509,14489790106124,13577531523617,13172173010802,12443388685576,11804613864124,11238380390275,10497535098948,10062409417477,9480729543960])
      (by decide) (by decide +kernel)))
    (above.join (M := 96000)
    (raise (by decide) (exclude (s := 96) (m := 5) (n := 23)
      (ts := [15266081348819,14753225143418,13845782531539,13441210807595,12711626721318,12069757075492,11498911989741,10749464059840,10308000288247,9716479681407])
      (by decide) (by decide +kernel)))
    (raise (by decide) (exclude (s := 88) (m := 5) (n := 24)
      (ts := [16266088130283,15742378407693,14811124270221,14394043673936,13639005231730,12971748737526,12376070679061,11590961207415,11126947282881,10503510174436])
      (by decide) (by decide +kernel)))))))

private theorem outer_ceiling : above [] 150000 680000 900000 :=
  (above.join (M := 282500)
    (raise (by decide) (exclude (s := 88) (m := 5) (n := 23)
      (ts := [16471612900129,15948366327654,15014566575568,14595089402446,13834002701807,13159823092264,12556931221429,11761125261907,11290287968004,10657240970181])
      (by decide) (by decide +kernel)))
    (above.join (M := 415000)
    (raise (by decide) (exclude (s := 80) (m := 5) (n := 26)
      (ts := [17345124537894,16811613810751,15856841651014,15426893380142,14645223539862,13951152691871,13329177188780,12506314079607,12018459101569,11361324926106])
      (by decide) (by decide +kernel)))
    (above.join (M := 547500)
    (raise (by decide) (exclude (s := 80) (m := 10) (n := 62)
      (ts := [17392067274309,16857839379248,15901188518616,15470195059105,14686385245353,13990216708675,13366250049405,12540648058327,12051136303653,11391755018694])
      (by decide) (by decide +kernel)))
    (above.join (M := 613750)
    (raise (by decide) (exclude (s := 80) (m := 14) (n := 85)
      (ts := [17406987414288,16872550597226,15915322694234,15484001829966,14699516021393,14002681084612,13378080163789,12551604387787,12061563698625,11401464831663])
      (by decide) (by decide +kernel)))
    (above.join (M := 646875)
    (raise (by decide) (exclude (s := 80) (m := 20) (n := 121)
      (ts := [17411488008844,16877035920287,15919697678660,15488299063248,14703637500913,14006617461041,13381833560405,12555098329914,12064897508398,11404578558629])
      (by decide) (by decide +kernel)))
    (raise (by decide) (exclude (s := 80) (m := 56) (n := 347)
      (ts := [17416349375675,16881823639092,15924288247415,15492779239015,14707891341215,14010649522399,13385655397703,12558631611267,12068256621142,11407701931080])
      (by decide) (by decide +kernel))))))))

end

theorem Quiet.global {e : Exterior} (he : Quiet e) :
    (∃ a : ℝ, Wall (speed e) (horizonScale e) a ∧ a ≤ 0.042) ∧
    ∀ r ∈ Icc (0.15:ℝ) 0.68, 0.10 ≤ speed e r := by
  have hi := inner_ceiling e he (nil_hits e)
  have ho := outer_ceiling e he (nil_hits e)
  norm_num [read,scale] at hi ho
  have h₀ : 0.35 ≤ speed e 0.15 := by
    have hh := hi (0.15:ℝ) (by norm_num)
    norm_num at hh
    linarith
  obtain ⟨a,hw⟩ := exists_wall (horizonScale_pos e) he.start.le he.cold h₀
  refine ⟨⟨a,hw,?_⟩,?_⟩
  · by_contra! h
    have hh := hi a (by linarith) (by linarith [hw.order])
    unfold speed at hh
    linarith [hw.speed]
  · intro r hr
    have hh := ho r (by linarith [hr.1]) (by linarith [hr.2])
    linarith

end HawkingRadiation.Uniform.ColdBox
