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

private def steps0 : List Slab :=
  [(33000,630000,17092804),(39000,680000,14479749),(45000,720000,12754961),
  (52000,740000,11329532),(61000,760000,10056990),(71000,780000,9086081),
  (85000,790000,8143080),(100000,800000,7429255),(125000,800000,6596254),
  (150000,800000,5992919),(180000,790000,5447918),(210000,780000,5044345),
  (250000,750000,4615772),(300000,690000,4168771),(350000,640000,3806627),
  (400000,580000,3496447),(450000,510000,3220196),(500000,440000,2971195),
  (560000,330000,2688658),(610000,250000,2474590),(650000,170000,2325433),
  (680000,110000,2224266)]

private def bins0 : List Bin :=
  [(360469,23),(431096,23),(563563,23),(860726,22),(1594188,20),
  (2994037,17),(4884124,14),(6791999,13),(8643035,11),(10610516,10),
  (12954485,9),(15649603,7),(18715823,6),(21778745,4),(24582430,2),
  (26000000,2)]

private lemma disk0 : Checker.check 0 5000 269745880 2515564 323529 5035150
    ((27000,350000,21338597)::steps0) bins0 = true := by decide +kernel
private lemma var0 : verified ((27000,350000,21338597)::steps0) = true := by decide +kernel

private lemma floor0_0 : above (tests 0 5000 680000 780000) 27000 33000 370000 :=
  (raise (by decide) (exclude (s := 88) (m := 24) (n := 159)
      (ts := [15921499082746,15378612811089,14413515963436,13981906080873,13202439032673,12516378644167,11906739497965,11108091510604,10639000032922,10012472888146])
      (by decide) (by decide +kernel)))

private lemma floor0_1 : above (tests 0 5000 680000 780000) 33000 39000 320000 :=
  (raise (by decide) (exclude (s := 88) (m := 24) (n := 156)
      (ts := [16017113371892,15478391178101,14520609209195,14092184822596,13318233210999,12636661956500,12030614706653,11235925788953,10768670022928,10143909405054])
      (by decide) (by decide +kernel)))

private lemma floor0_2 : above (tests 0 5000 680000 780000) 39000 45000 280000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 162)
      (ts := [16853834913024,16308790386415,15337589133551,14902196488872,14114023534405,13418065937702,12797648917829,11981691682093,11500556887287,10855539511543])
      (by decide) (by decide +kernel)))

private lemma floor0_3 : above (tests 0 5000 680000 780000) 45000 52000 260000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 156)
      (ts := [16920051151480,16377728172420,15411203889762,14977793138017,14192941491431,13499542486153,12881028143569,12066904597083,11586433906361,10941751165912])
      (by decide) (by decide +kernel)))

private lemma floor0_4 : above (tests 0 5000 680000 780000) 52000 61000 240000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 156)
      (ts := [16993778169880,16453934417574,15491456328864,15059661308285,14277339461954,13585669539388,12968225778840,12154732729135,11674174354969,11028792545912])
      (by decide) (by decide +kernel)))

private lemma floor0_5 : above (tests 0 5000 680000 780000) 61000 71000 220000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 158)
      (ts := [17062341584302,16524502311650,15565129170825,15134492828918,14353830471638,13663091585673,13046001939387,12232223610653,11751070739448,11104374353650])
      (by decide) (by decide +kernel)))

private lemma floor0_6 : above (tests 0 5000 680000 780000) 71000 85000 210000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 155)
      (ts := [17123424982667,16587200676935,15630228869845,15200434813823,14420866606612,13730579770364,13113446913079,12298927983990,11816961344448,11168730542797])
      (by decide) (by decide +kernel)))

private lemma floor0_7 : above (tests 0 5000 680000 780000) 85000 100000 200000 :=
  (raise (by decide) (exclude (s := 80) (m := 19) (n := 139)
      (ts := [17180045063501,16644942012923,15689430743419,15260040284800,14480765039152,13790237948193,13172479152133,12356538416647,11873419194777,11223292622684])
      (by decide) (by decide +kernel)))

private lemma floor0_8 : above (tests 0 5000 680000 780000) 100000 125000 200000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 158)
      (ts := [17241954099603,16707581832009,15752671096286,15323243961270,14543406885051,13851852764711,13232768568829,12414528035299,11929778159332,11277178362996])
      (by decide) (by decide +kernel)))

private lemma floor0_9 : above (tests 0 5000 680000 780000) 125000 150000 200000 :=
  (raise (by decide) (exclude (s := 80) (m := 19) (n := 140)
      (ts := [17285992883115,16751979366556,15797185678506,15367587108094,14587085876801,13894575862101,13274363287350,12454276535321,11968265312137,11313800285271])
      (by decide) (by decide +kernel)))

private lemma floor0_10 : above (tests 0 5000 680000 780000) 150000 180000 210000 :=
  (raise (by decide) (exclude (s := 80) (m := 19) (n := 132)
      (ts := [17319977683925,16786052760001,15830983067314,15401083691910,14619773188580,13926285238457,13305014331452,12483304295092,11996231132466,11340242500438])
      (by decide) (by decide +kernel)))

private lemma floor0_11 : above (tests 0 5000 680000 780000) 180000 210000 220000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 156)
      (ts := [17346683547926,16812663863004,15857061057224,15426783579502,14644595399192,13950152053831,13327910395090,12504786401007,12016821638574,11359586950654])
      (by decide) (by decide +kernel)))

private lemma floor0_12 : above (tests 0 5000 680000 780000) 210000 250000 250000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 161)
      (ts := [17367184247966,16833033274242,15876915338183,15446303158800,14663370203045,13968143342926,13345122649352,12520883830733,12032224671071,11374027650383])
      (by decide) (by decide +kernel)))

private lemma floor0_13 : above (tests 0 5000 680000 780000) 250000 300000 310000 :=
  (raise (by decide) (exclude (s := 80) (m := 19) (n := 131)
      (ts := [17379826666233,16845590413380,15889140668305,15458314962280,14674910768766,13979192161915,13355685225222,12530753630214,12041664208551,11382872043982])
      (by decide) (by decide +kernel)))

private lemma floor0_14 : above (tests 0 5000 680000 780000) 300000 350000 360000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 166)
      (ts := [17391383904133,16857053540341,15900262625271,15469223736860,14685357431609,13989164386182,13365193679048,12539608312521,12050116300336,11390771057040])
      (by decide) (by decide +kernel)))

private lemma floor0_15 : above (tests 0 5000 680000 780000) 350000 400000 420000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 168)
      (ts := [17399382774550,16864990335221,15907967819997,15476782858921,14692598372257,13996077384492,13371785404564,12545746519953,12055975060551,11396245854144])
      (by decide) (by decide +kernel)))

private lemma floor0_16 : above (tests 0 5000 680000 780000) 400000 450000 490000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 168)
      (ts := [17404706548998,16870270982978,15913090478647,15481806467539,14697406910064,14000664892894,13376156853330,12549813651570,12059855037292,11399869089407])
      (by decide) (by decide +kernel)))

private lemma floor0_17 : above (tests 0 5000 680000 780000) 450000 500000 560000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 160)
      (ts := [17409870622257,16875390609621,15918051215637,15486668504736,14702055888599,14005096171933,13380376254868,12553735840615,12063595013579,11403359681874])
      (by decide) (by decide +kernel)))

private lemma floor0_18 : above (tests 0 5000 680000 780000) 500000 560000 670000 :=
  (raise (by decide) (exclude (s := 80) (m := 19) (n := 138)
      (ts := [17412955352532,16878445810462,15921008140677,15489565557880,14704824680393,14007734581976,13382888110896,12556070502415,12065821165162,11405437419421])
      (by decide) (by decide +kernel)))

private lemma floor0_19 : above (tests 0 5000 680000 780000) 560000 610000 750000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 164)
      (ts := [17415709179915,16881179337539,15923658951724,15492163497381,14707307495605,14010099308131,13385137850725,12558159108422,12067811139380,11407292629206])
      (by decide) (by decide +kernel)))

private lemma floor0_20 : above (tests 0 5000 680000 780000) 610000 650000 830000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 170)
      (ts := [17416753882669,16882206573072,15924640404127,15493119713137,14708212617921,14010955042850,13385947271312,12558905608200,12068519967658,11407950777924])
      (by decide) (by decide +kernel)))

private lemma floor0_21 : above (tests 0 5000 680000 780000) 650000 680000 890000 :=
  (raise (by decide) (exclude (s := 80) (m := 24) (n := 168)
      (ts := [17418005179062,16883443426521,15925829868047,15494280960321,14709314761529,14011998638341,13386935246450,12559817375822,12069385896927,11408754901845])
      (by decide) (by decide +kernel)))

private lemma levels0 : Levels (tests 0 5000 680000 780000) 680000 27000 steps0 := by
  refine .extra (by decide) (by decide) floor0_0 ?_
  refine .extra (by decide) (by decide) floor0_1 ?_
  refine .extra (by decide) (by decide) floor0_2 ?_
  refine .extra (by decide) (by decide) floor0_3 ?_
  refine .extra (by decide) (by decide) floor0_4 ?_
  refine .extra (by decide) (by decide) floor0_5 ?_
  refine .extra (by decide) (by decide) floor0_6 ?_
  refine .extra (by decide) (by decide) floor0_7 ?_
  refine .extra (by decide) (by decide) floor0_8 ?_
  refine .extra (by decide) (by decide) floor0_9 ?_
  refine .extra (by decide) (by decide) floor0_10 ?_
  refine .extra (by decide) (by decide) floor0_11 ?_
  refine .extra (by decide) (by decide) floor0_12 ?_
  refine .extra (by decide) (by decide) floor0_13 ?_
  refine .extra (by decide) (by decide) floor0_14 ?_
  refine .extra (by decide) (by decide) floor0_15 ?_
  refine .extra (by decide) (by decide) floor0_16 ?_
  refine .extra (by decide) (by decide) floor0_17 ?_
  refine .extra (by decide) (by decide) floor0_18 ?_
  refine .extra (by decide) (by decide) floor0_19 ?_
  refine .extra (by decide) (by decide) floor0_20 ?_
  refine .extra (by decide) (by decide) floor0_21 ?_
  exact .nil

private lemma block0 : Block 0 5000 680000 780000 :=
  block (by decide) (by decide) (by decide) levels0 var0 disk0
    (by norm_num [read,scale]) (by norm_num [read,scale,score])

private def steps1 : List Slab :=
  [(34000,350000,25475528),(41000,440000,20973733),(49000,510000,17794040),
  (61000,550000,14813108),(80000,590000,12140258),(105000,620000,9972102),
  (150000,620000,7890672),(240000,550000,5584421),(350000,460000,4164241),
  (470000,320000,3195121),(590000,170000,2555307),(680000,100000,2220497),
  (780000,100000,1939104)]

private def bins1 : List Bin :=
  [(194669,14),(220493,14),(261178,14),(320632,14),(400494,13),
  (523557,12),(734301,12),(1098944,11),(1858022,11),(3103491,10),
  (4739938,9),(6432129,8),(8034213,8),(9656293,7),(11236585,6),
  (12819353,6),(14469651,5),(16121761,4),(17804075,3),(19502035,2),
  (21418570,2),(23791815,1),(26000000,1)]

private lemma disk1 : Checker.check 0 5000 538969950 4913768 179487 3333240
    ((27000,350000,33272370)::steps1) bins1 = true := by decide +kernel
private lemma var1 : verified ((27000,350000,33272370)::steps1) = true := by decide +kernel

private lemma floor1_1 : above (tests 0 5000 780000 1100000) 34000 41000 560000 :=
  (raise (by decide) (exclude (s := 88) (m := 10) (n := 65)
      (ts := [15505977880389,14962349781472,14001631297389,13574302389094,12806090795203,12133531151461,11538529044834,10762467660705,10308243713500,9703141873232])
      (by decide) (by decide +kernel)))

private lemma floor1_2 : above (tests 0 5000 780000 1100000) 41000 49000 490000 :=
  (raise (by decide) (exclude (s := 88) (m := 10) (n := 71)
      (ts := [15714754972766,15177279928674,14226235330492,13802604318660,13039892240905,12370729941932,11777450062527,11001569768496,10546253134174,9938202473434])
      (by decide) (by decide +kernel)))

private lemma floor1_3 : above (tests 0 5000 780000 1100000) 49000 61000 450000 :=
  (raise (by decide) (exclude (s := 88) (m := 10) (n := 67)
      (ts := [15894545401539,15362158616665,14418926448010,13998177941571,13239534491123,12572577327758,11980040415111,11203225545270,10746280451583,10134745923091])
      (by decide) (by decide +kernel)))

private lemma floor1_4 : above (tests 0 5000 780000 1100000) 61000 80000 410000 :=
  (raise (by decide) (exclude (s := 88) (m := 10) (n := 69)
      (ts := [16100935342507,15572616998465,14634746108010,14215532777435,13458171259952,12790644475706,12196192376830,11414795192778,10954051072157,10336177117269])
      (by decide) (by decide +kernel)))

private lemma floor1_5 : above (tests 0 5000 780000 1100000) 80000 105000 380000 :=
  (raise (by decide) (exclude (s := 88) (m := 10) (n := 64)
      (ts := [16265364347249,15739325311298,14803752568643,14384790185311,13626601348262,12956950588058,12359510005586,11572663170138,11107939292292,10483906976356])
      (by decide) (by decide +kernel)))

private lemma floor1_6 : above (tests 0 5000 780000 1100000) 105000 150000 380000 :=
  (raise (by decide) (exclude (s := 88) (m := 10) (n := 66)
      (ts := [16421726383623,15896448630431,14960303999760,14540292440754,13779000928294,13105390299813,12503532078187,11709737825663,11240384402652,10609616270656])
      (by decide) (by decide +kernel)))

private lemma floor1_7 : above (tests 0 5000 780000 1100000) 150000 240000 450000 :=
  (raise (by decide) (exclude (s := 80) (m := 10) (n := 69)
      (ts := [17284996984767,16751528720348,15797852587093,15368763625595,14589132565192,13897295316746,13277586195385,12458010598831,11972219558457,11317958352172])
      (by decide) (by decide +kernel)))

private lemma floor1_8 : above (tests 0 5000 780000 1100000) 240000 350000 540000 :=
  (raise (by decide) (exclude (s := 80) (m := 10) (n := 68)
      (ts := [17358021569894,16824008202365,15868304484415,15437929575826,14655481575012,13960723607361,13338140041484,12514488902436,12026177565438,11368443323747])
      (by decide) (by decide +kernel)))

private lemma floor1_9 : above (tests 0 5000 780000 1100000) 350000 470000 680000 :=
  (raise (by decide) (exclude (s := 80) (m := 10) (n := 67)
      (ts := [17389929740256,16855665120511,15899012477384,15468039724740,14684293831105,13988204232014,13364321429029,12538843899156,12049410999830,11390139735228])
      (by decide) (by decide +kernel)))

private lemma floor1_10 : above (tests 0 5000 780000 1100000) 470000 590000 830000 :=
  (raise (by decide) (exclude (s := 80) (m := 10) (n := 73)
      (ts := [17407832829263,16873384870573,15916133774385,15484800533331,14700288682162,14003426737092,13378798662321,12552283125054,12062217073923,11402082303526])
      (by decide) (by decide +kernel)))

private lemma levels1 : Levels (tests 0 5000 780000 1100000) 780000 27000 steps1 := by
  refine .bare (by decide) (by decide) ?_
  refine .extra (by decide) (by decide) floor1_1 ?_
  refine .extra (by decide) (by decide) floor1_2 ?_
  refine .extra (by decide) (by decide) floor1_3 ?_
  refine .extra (by decide) (by decide) floor1_4 ?_
  refine .extra (by decide) (by decide) floor1_5 ?_
  refine .extra (by decide) (by decide) floor1_6 ?_
  refine .extra (by decide) (by decide) floor1_7 ?_
  refine .extra (by decide) (by decide) floor1_8 ?_
  refine .extra (by decide) (by decide) floor1_9 ?_
  refine .extra (by decide) (by decide) floor1_10 ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  exact .nil

private lemma block1 : Block 0 5000 780000 1100000 :=
  block (by decide) (by decide) (by decide) levels1 var1 disk1
    (by norm_num [read,scale]) (by norm_num [read,scale,score])

private def steps2 : List Slab :=
  [(34000,350000,31811151),(41000,350000,26676644),(49000,350000,22604965),
  (61000,350000,18499912),(80000,390000,14736898),(105000,440000,11783027),
  (150000,440000,8947311),(240000,360000,5856060),(350000,280000,4105880),
  (470000,170000,3114875),(590000,100000,2520932),(680000,100000,2213042),
  (780000,100000,1931649),(900000,100000,1676519),(1050000,100000,1439613),
  (1100000,100000,1375001)]

private def bins2 : List Bin :=
  [(158037,17),(191917,17),(223325,15),(254782,15),(286612,14),
  (317431,13),(351564,13),(386113,12),(428896,12),(476419,12),
  (521855,12),(593190,11),(699410,11),(858622,11),(1085708,11),
  (1473313,10),(2015315,10),(2692897,9),(3472179,9),(4132376,8),
  (5018279,8),(5890325,8),(6671709,7),(7530591,7),(8293187,7),
  (9184940,6),(10060900,6),(11209630,5),(12528497,4),(14346986,4),
  (16694930,3),(19775471,2),(23650071,1),(26000000,1)]

private lemma disk2 : Checker.check 0 5000 631400500 14792481 127273 1302270
    ((27000,350000,39607993)::steps2) bins2 = true := by decide +kernel
private lemma var2 : verified ((27000,350000,39607993)::steps2) = true := by decide +kernel

private lemma floor2_4 : above (tests 0 5000 1100000 0) 61000 80000 610000 :=
  (raise (by decide) (exclude (s := 96) (m := 8) (n := 41)
      (ts := [15141965325401,14626480501313,13716058166917,13310890931945,12581419648661,11940916722807,11372260630181,10627001273536,10188650646164,9601975450491])
      (by decide) (by decide +kernel)))

private lemma floor2_5 : above (tests 0 5000 1100000 0) 80000 105000 560000 :=
  (raise (by decide) (exclude (s := 88) (m := 8) (n := 45)
      (ts := [16072432314879,15547458768729,14616553246782,14200684039769,13449415754384,12787066331403,12196894076063,11420455611158,10962216869608,10347173046490])
      (by decide) (by decide +kernel)))

private lemma floor2_6 : above (tests 0 5000 1100000 0) 105000 150000 560000 :=
  (raise (by decide) (exclude (s := 88) (m := 8) (n := 49)
      (ts := [16307320255797,15782894862756,14849968618961,14431993504665,13675143525387,13006115017212,12408749319782,11621304752868,11155870100300,10530496546064])
      (by decide) (by decide +kernel)))

private lemma floor2_7 : above (tests 0 5000 1100000 0) 150000 240000 640000 :=
  (raise (by decide) (exclude (s := 88) (m := 8) (n := 50)
      (ts := [16493789652024,15968508963217,15031475065718,14610699893887,13847482701077,13171637720952,12567415872764,11770060478633,11298405892036,10664364347542])
      (by decide) (by decide +kernel)))

private lemma floor2_8 : above (tests 0 5000 1100000 0) 240000 350000 720000 :=
  (raise (by decide) (exclude (s := 80) (m := 8) (n := 48)
      (ts := [17328637679642,16794886919161,15840094535132,15410279825043,14629034956306,13935502021625,13314109027133,12492127573229,12004840470031,11348509480209])
      (by decide) (by decide +kernel)))

private lemma floor2_9 : above (tests 0 5000 1100000 0) 350000 470000 830000 :=
  (raise (by decide) (exclude (s := 80) (m := 8) (n := 51)
      (ts := [17376059110774,16841934325025,15885734620484,15455034731930,14671869731838,13976367628269,13353053415706,12528370482798,12039423720083,11380817142522])
      (by decide) (by decide +kernel)))

private lemma levels2 : Levels (tests 0 5000 1100000 0) 1100000 27000 steps2 := by
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .extra (by decide) (by decide) floor2_4 ?_
  refine .extra (by decide) (by decide) floor2_5 ?_
  refine .extra (by decide) (by decide) floor2_6 ?_
  refine .extra (by decide) (by decide) floor2_7 ?_
  refine .extra (by decide) (by decide) floor2_8 ?_
  refine .extra (by decide) (by decide) floor2_9 ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  exact .nil

private lemma block2 : Block 0 5000 1100000 0 :=
  block (by decide) (by decide) (by decide) levels2 var2 disk2
    (by norm_num [read,scale]) (by norm_num [read,scale,score])

theorem range1 : Span 0 5000 := by
  apply span
  exact (Block.split (B := 780000) (by decide) block0
    (Block.split (B := 1100000) (by decide) block1
    block2))

end HawkingRadiation.Uniform.ColdBox
