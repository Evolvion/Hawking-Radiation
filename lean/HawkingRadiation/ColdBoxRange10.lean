import HawkingRadiation.ColdBoxAssembly

/-! # Verified numerical tests for one wall bracket
The slabs are (right radius, lower speed, variation upper bound).
The bins are (upper frequency, number of slabs to reach the cut).
Numerical units are millionths.
-/
namespace HawkingRadiation.Uniform.ColdBox
open ColdWall
open ColdWall.Checker (Slab Bin)

set_option maxHeartbeats 10000000
set_option maxRecDepth 22000

private def steps20 : List Slab :=
  [(45000,350000,17122159),(52000,390000,14230918),(61000,450000,11726976),
  (72000,510000,9727088),(88000,570000,7922794),(110000,620000,6458020),
  (150000,650000,4997412),(210000,670000,3903125),(300000,670000,3065266),
  (400000,670000,2556514),(500000,660000,2238263),(610000,640000,1963983),
  (680000,640000,1835643),(760000,620000,1712344),(900000,570000,1530895),
  (1100000,500000,1326348),(1250000,470000,1210001)]

private def bins20 : List Bin :=
  [(555606,18),(917033,17),(1386287,15),(1896273,13),(2397794,12),
  (2881900,11),(3326069,10),(3754250,10),(4123194,10),(4516420,9),
  (4922064,9),(5314151,9),(5647146,9),(6001007,8),(6388494,8),
  (6776979,8),(7142486,8),(7454740,8),(7771013,7),(8121091,7),
  (8498081,7),(8869598,7),(9213510,7),(9530359,6),(9878371,6),
  (10261397,6),(10647515,6),(11024831,6),(11392766,5),(11821456,5),
  (12308167,5),(12830350,5),(13391265,4),(14113505,4),(14971748,4),
  (16029520,3),(17558242,3),(19751797,2),(23739616,2),(26000000,1)]

private lemma disk20 : Checker.check 35000 39000 13375060 3286654 360000 496950
    ((39000,350000,20617887)::steps20) bins20 = true := by decide +kernel
private lemma var20 : verified ((39000,350000,20617887)::steps20) = true := by decide +kernel

private lemma floor20_1 : above (tests 35000 39000 1250000 0) 45000 52000 610000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 49)
      (ts := [14319993429306,13788819098274,12858110558563,12447330917560,11713629413287,11076070480286,10515520290178,9788914001933,9365798906347,8804358251241])
      (by decide) (by decide +kernel)))

private lemma floor20_2 : above (tests 35000 39000 1250000 0) 52000 61000 550000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 47)
      (ts := [14352228800352,13820941915461,12889491400728,12478155631402,11743113140436,11104043894989,10541928203702,9813021610707,9388461951062,8825033030186])
      (by decide) (by decide +kernel)))

private lemma floor20_3 : above (tests 35000 39000 1250000 0) 61000 72000 490000 :=
  (raise (by decide) (exclude (s := 96) (m := 8) (n := 39)
      (ts := [14396061858133,13864980623495,12933322921015,12521656647001,11785653535992,11145369160311,10581905578228,9850893559890,9424940988675,8859500901421])
      (by decide) (by decide +kernel)))

private lemma floor20_4 : above (tests 35000 39000 1250000 0) 72000 88000 430000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 56)
      (ts := [14406327054253,13874214364684,12940457734539,12527780522035,11789910141236,11148006054228,10583178142930,9850556913215,9423780757119,8857403540236])
      (by decide) (by decide +kernel)))

private lemma floor20_5 : above (tests 35000 39000 1250000 0) 88000 110000 380000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 51)
      (ts := [14420952729730,13888571960038,12954110040780,12541038096881,11802359926720,11159671042357,10594109817195,9860504216166,9433148035187,8866003586927])
      (by decide) (by decide +kernel)))

private lemma floor20_6 : above (tests 35000 39000 1250000 0) 110000 150000 350000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 52)
      (ts := [14435821396314,13903135136488,12967874915231,12554363879426,11814803313237,11171274661301,10604941164970,9870313373989,9442360920363,8874433159887])
      (by decide) (by decide +kernel)))

private lemma floor20_7 : above (tests 35000 39000 1250000 0) 150000 210000 330000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 52)
      (ts := [14445419080584,13912482548691,12976608206390,12562773627249,11822583171094,11178474086502,10611619358660,9876316315802,9447976415846,8879545911465])
      (by decide) (by decide +kernel)))

private lemma floor20_8 : above (tests 35000 39000 1250000 0) 210000 300000 330000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 54)
      (ts := [14449075868995,13916040577598,12979913024911,12565945219139,11825498629162,11181157699465,10614098028220,9878533615433,9450045641302,8881424838096])
      (by decide) (by decide +kernel)))

private lemma floor20_9 : above (tests 35000 39000 1250000 0) 300000 400000 330000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 58)
      (ts := [14449957854324,13916903857131,12980716295960,12566715305579,11826204381775,11181805342449,10614694637206,9879065679476,9450541407657,8881874223471])
      (by decide) (by decide +kernel)))

private lemma floor20_10 : above (tests 35000 39000 1250000 0) 400000 500000 340000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 59)
      (ts := [14450328997453,13917261624773,12981043737708,12567027888363,11826489630179,11182066813101,10614935614598,9879281019380,9450742398323,8882056897438])
      (by decide) (by decide +kernel)))

private lemma floor20_11 : above (tests 35000 39000 1250000 0) 500000 610000 360000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 63)
      (ts := [14450413860476,13917342738383,12981116380254,12567096480221,11826550974470,11182122073070,10614985794900,9879325055966,9450783096657,8882093436324])
      (by decide) (by decide +kernel)))

private lemma floor20_12 : above (tests 35000 39000 1250000 0) 610000 680000 360000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 63)
      (ts := [14450783381257,13917691835615,12981429994590,12567394745091,11826822495260,11182371159676,10615215833429,9879531395967,9450976168785,8882269520866])
      (by decide) (by decide +kernel)))

private lemma floor20_13 : above (tests 35000 39000 1250000 0) 680000 760000 380000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 64)
      (ts := [14450732859162,13917645149618,12981389278939,12567356436431,11826788214842,11182340136730,10615187508108,9879506351971,9450952928213,8882248554884])
      (by decide) (by decide +kernel)))

private lemma floor20_14 : above (tests 35000 39000 1250000 0) 760000 900000 430000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 70)
      (ts := [14450549467946,13917468004904,12981224086074,12567196879014,11826639167603,11182200582498,10615056490101,9879386545775,9450839675193,8882143969288])
      (by decide) (by decide +kernel)))

private lemma floor20_15 : above (tests 35000 39000 1250000 0) 900000 1100000 500000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 67)
      (ts := [14450560498127,13917477122845,12981230361177,12567202106974,11826642821130,11182203146783,10615058283627,9879387561988,9450840337100,8882144254974])
      (by decide) (by decide +kernel)))

private lemma floor20_16 : above (tests 35000 39000 1250000 0) 1100000 1250000 530000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 70)
      (ts := [14450277656573,13917210361886,12980990996108,12566974495175,11826435644508,11182013109517,10614882811295,9879230230417,9450693169934,8882010106899])
      (by decide) (by decide +kernel)))

private lemma levels20 : Levels (tests 35000 39000 1250000 0) 1250000 39000 steps20 := by
  refine .bare (by decide) (by decide) ?_
  refine .extra (by decide) (by decide) floor20_1 ?_
  refine .extra (by decide) (by decide) floor20_2 ?_
  refine .extra (by decide) (by decide) floor20_3 ?_
  refine .extra (by decide) (by decide) floor20_4 ?_
  refine .extra (by decide) (by decide) floor20_5 ?_
  refine .extra (by decide) (by decide) floor20_6 ?_
  refine .extra (by decide) (by decide) floor20_7 ?_
  refine .extra (by decide) (by decide) floor20_8 ?_
  refine .extra (by decide) (by decide) floor20_9 ?_
  refine .extra (by decide) (by decide) floor20_10 ?_
  refine .extra (by decide) (by decide) floor20_11 ?_
  refine .extra (by decide) (by decide) floor20_12 ?_
  refine .extra (by decide) (by decide) floor20_13 ?_
  refine .extra (by decide) (by decide) floor20_14 ?_
  refine .extra (by decide) (by decide) floor20_15 ?_
  refine .extra (by decide) (by decide) floor20_16 ?_
  exact .nil

private lemma block20 : Block 35000 39000 1250000 0 :=
  block (by decide) (by decide) (by decide) levels20 var20 disk20
    (by norm_num [read,scale]) (by norm_num [read,scale,score])

theorem range10 : Span 35000 39000 := by
  apply span
  apply Block.expand (B := 1250000)
  · exact (raise (by decide) (exclude (s := 88) (m := 5) (n := 34)
      (ts := [15285578505507,14739968594493,13778151046680,13351334509673,12585607199643,11916867903409,11326508818523,10558234317647,10109440767100,9512517621525])
      (by decide) (by decide +kernel)))
  exact block20

end HawkingRadiation.Uniform.ColdBox
