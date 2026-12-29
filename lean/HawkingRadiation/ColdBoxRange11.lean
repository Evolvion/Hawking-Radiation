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

private def steps21 : List Slab :=
  [(52000,390000,12413540),(61000,470000,9989043),(72000,540000,8094347),
  (88000,600000,6396113),(110000,660000,5058612),(150000,710000,3801641),
  (210000,750000,2920687),(300000,780000,2319971),(400000,800000,1992886),
  (500000,810000,1797635),(610000,810000,1635158),(680000,810000,1559132),
  (760000,800000,1489084),(900000,780000,1385004),(1100000,750000,1271366),
  (1250000,750000,1210001)]

private def bins21 : List Bin :=
  [(429760,17),(636865,17),(1015494,17),(1462750,15),(1925910,13),
  (2377671,11),(2829759,10),(3292861,10),(3770814,9),(4241903,9),
  (4726233,8),(5249915,8),(5765843,8),(6299475,7),(6882495,7),
  (7464650,7),(8024648,6),(8663884,6),(9333643,6),(9993076,5),
  (10765588,5),(11597819,5),(12549826,4),(13676992,4),(15062013,3),
  (16834132,3),(19507686,2),(24986061,1),(26000000,1)]

private lemma disk21 : Checker.check 39000 42000 4452930 2577605 352000 425190
    ((45000,350000,15304781)::steps21) bins21 = true := by decide +kernel
private lemma var21 : verified ((45000,350000,15304781)::steps21) = true := by decide +kernel

private lemma floor21_0 : above (tests 39000 42000 1250000 0) 45000 52000 610000 :=
  (raise (by decide) (exclude (s := 96) (m := 10) (n := 60)
      (ts := [14396679726452,13867781032827,12940682688049,12531302524688,11799723734819,11163532941308,10603742250639,9877386480064,9453979874348,8891593483469])
      (by decide) (by decide +kernel)))

private lemma floor21_1 : above (tests 39000 42000 1250000 0) 52000 61000 530000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 61)
      (ts := [14385241551961,13855910844315,12928103576435,12518440312847,11786423627636,11149947261124,10590001305515,9863611510596,9440287251067,8878141062925])
      (by decide) (by decide +kernel)))

private lemma floor21_2 : above (tests 39000 42000 1250000 0) 61000 72000 460000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 60)
      (ts := [14392796244036,13863394948244,12935322732293,12525487240183,11793086202698,11156206764012,10595865039360,9868924057307,9445268626828,8882682182854])
      (by decide) (by decide +kernel)))

private lemma floor21_3 : above (tests 39000 42000 1250000 0) 72000 88000 400000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 57)
      (ts := [14399075136960,13869562342939,12941198563428,12531198126319,11798454885905,11161237884196,10600577526635,9873206438074,9449297576985,8886377317460])
      (by decide) (by decide +kernel)))

private lemma floor21_4 : above (tests 39000 42000 1250000 0) 88000 110000 340000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 58)
      (ts := [14408277828760,13878575629152,12949736725031,12539477008024,11806211419820,11168494306093,10607371404167,9879384886006,9455115676215,8891720698285])
      (by decide) (by decide +kernel)))

private lemma floor21_5 : above (tests 39000 42000 1250000 0) 110000 150000 290000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 66)
      (ts := [14416385355554,13886494204182,12957192583154,12546686360573,11812934101373,11174760548444,10613221403253,9884686925922,9460098900626,8896285395647])
      (by decide) (by decide +kernel)))

private lemma floor21_6 : above (tests 39000 42000 1250000 0) 150000 210000 250000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 61)
      (ts := [14419100437457,13889169499886,12959734029105,12549149027328,11815235341072,11176906878143,10615225059289,9886501795068,9461803718934,8897845736651])
      (by decide) (by decide +kernel)))

private lemma floor21_7 : above (tests 39000 42000 1250000 0) 210000 300000 220000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 72)
      (ts := [14420923507127,13890934249385,12961365002236,12550712670307,11816671915095,11178229751860,10616447823666,9887596934144,9462826439471,8898775172391])
      (by decide) (by decide +kernel)))

private lemma floor21_8 : above (tests 39000 42000 1250000 0) 300000 400000 200000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 70)
      (ts := [14421278309984,13891280373859,12961687772659,12551023040409,11816958388203,11178494522762,10616693326433,9887817709849,9463033115240,8898963617946])
      (by decide) (by decide +kernel)))

private lemma floor21_9 : above (tests 39000 42000 1250000 0) 400000 500000 190000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 83)
      (ts := [14421416284546,13891411582791,12961805591583,12551134689747,11817059022271,11178585814455,10616776704031,9887891348238,9463101379813,8899025105644])
      (by decide) (by decide +kernel)))

private lemma floor21_10 : above (tests 39000 42000 1250000 0) 500000 610000 190000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 84)
      (ts := [14421455647541,13891449914241,12961841331943,12551169091318,11817090873431,11178615365191,10616804215377,9887916237351,9463124767667,8899046542656])
      (by decide) (by decide +kernel)))

private lemma floor21_11 : above (tests 39000 42000 1250000 0) 610000 680000 190000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 80)
      (ts := [14421443545265,13891437807227,12961829339833,12551157214203,11817079306352,11178604172724,10616793426051,9887906060159,9463114986779,8899037325000])
      (by decide) (by decide +kernel)))

private lemma floor21_12 : above (tests 39000 42000 1250000 0) 680000 760000 200000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 74)
      (ts := [14421226983955,13891236437477,12961652727843,12550990827893,11816930188782,11178469079681,10616669949708,9887796695747,9463013367627,8898945466787])
      (by decide) (by decide +kernel)))

private lemma floor21_13 : above (tests 39000 42000 1250000 0) 760000 900000 220000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 76)
      (ts := [14421216270047,13891225565338,12961641825351,12550980004444,11816919631219,11178458867334,10616660115443,9887787437620,9463004481858,8898937108453])
      (by decide) (by decide +kernel)))

private lemma floor21_14 : above (tests 39000 42000 1250000 0) 900000 1100000 250000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 77)
      (ts := [14421296243903,13891298908020,12961704615835,12551038539608,11816971129941,11178504798262,10616701539256,9887823518986,9463037694693,8898966771874])
      (by decide) (by decide +kernel)))

private lemma floor21_15 : above (tests 39000 42000 1250000 0) 1100000 1250000 250000 :=
  (raise (by decide) (exclude (s := 96) (m := 12) (n := 80)
      (ts := [14421169346318,13891181371678,12961602235804,12550942377575,11816885405242,11178427486206,10616631148636,9887761475609,9462980202870,8898914984806])
      (by decide) (by decide +kernel)))

private lemma levels21 : Levels (tests 39000 42000 1250000 0) 1250000 45000 steps21 := by
  refine .extra (by decide) (by decide) floor21_0 ?_
  refine .extra (by decide) (by decide) floor21_1 ?_
  refine .extra (by decide) (by decide) floor21_2 ?_
  refine .extra (by decide) (by decide) floor21_3 ?_
  refine .extra (by decide) (by decide) floor21_4 ?_
  refine .extra (by decide) (by decide) floor21_5 ?_
  refine .extra (by decide) (by decide) floor21_6 ?_
  refine .extra (by decide) (by decide) floor21_7 ?_
  refine .extra (by decide) (by decide) floor21_8 ?_
  refine .extra (by decide) (by decide) floor21_9 ?_
  refine .extra (by decide) (by decide) floor21_10 ?_
  refine .extra (by decide) (by decide) floor21_11 ?_
  refine .extra (by decide) (by decide) floor21_12 ?_
  refine .extra (by decide) (by decide) floor21_13 ?_
  refine .extra (by decide) (by decide) floor21_14 ?_
  refine .extra (by decide) (by decide) floor21_15 ?_
  exact .nil

private lemma block21 : Block 39000 42000 1250000 0 :=
  block (by decide) (by decide) (by decide) levels21 var21 disk21
    (by norm_num [read,scale]) (by norm_num [read,scale,score])

theorem range11 : Span 39000 42000 := by
  apply span
  apply Block.expand (B := 1250000)
  · exact (raise (by decide) (exclude (s := 96) (m := 5) (n := 28)
      (ts := [14565713412218,14037127585548,13108069809466,12696835898179,11960507499036,11318777341191,10753122031724,10017935840253,9588832329508,9018363399010])
      (by decide) (by decide +kernel)))
  exact block21

end HawkingRadiation.Uniform.ColdBox
