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

private def steps18 : List Slab :=
  [(39000,350000,21963679),(45000,350000,18467951),(52000,400000,15618591),
  (61000,460000,13154371),(71000,510000,11310684),(85000,550000,9588230),
  (100000,590000,8376758),(125000,600000,7031757),(150000,640000,6177756),
  (190000,630000,5259158),(240000,620000,4460363),(300000,610000,3821611),
  (400000,550000,3132859),(500000,520000,2650608),(570000,510000,2406343),
  (630000,480000,2231154),(680000,470000,2106678),(750000,430000,1950412),
  (850000,370000,1754881),(1000000,280000,1506321),(1100000,260000,1375001)]

private def bins18 : List Bin :=
  [(396595,22),(529937,22),(736945,21),(1042617,20),(1426174,18),
  (1851455,16),(2272916,14),(2731810,14),(3206527,13),(3700729,13),
  (4191651,12),(4684819,12),(5188570,11),(5683400,11),(6164130,10),
  (6670113,10),(7141365,10),(7631000,9),(8095042,9),(8531637,8),
  (8991780,8),(9435000,8),(9847477,7),(10277987,7),(10688645,7),
  (11067418,7),(11471558,6),(11890455,6),(12311817,6),(12722703,5),
  (13201436,5),(13713311,5),(14229319,5),(14870338,4),(15648647,4),
  (16572118,3),(17892237,3),(19704121,2),(22651239,2),(26000000,1)]

private lemma disk18 : Checker.check 27000 31000 26810460 5201874 336364 956800
    ((33000,350000,26730580)::steps18) bins18 = true := by decide +kernel
private lemma var18 : verified ((33000,350000,26730580)::steps18) = true := by decide +kernel

private lemma floor18_2 : above (tests 27000 31000 1100000 0) 45000 52000 600000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 70)
      (ts := [14135740946029,13596948584225,12653031669254,12236583376996,11493227261316,10848021236922,10281569146435,9548870512813,9123234075257,8559880746736])
      (by decide) (by decide +kernel)))

private lemma floor18_3 : above (tests 27000 31000 1100000 0) 52000 61000 540000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 71)
      (ts := [14188178514094,13649287798124,12704411664822,12287209211777,11541998743838,10894670173330,10325990066544,9589970106890,9162217770657,8595909591743])
      (by decide) (by decide +kernel)))

private lemma floor18_4 : above (tests 27000 31000 1100000 0) 61000 71000 490000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 73)
      (ts := [14247405399500,13708160100374,12761744615686,12343490871864,11595857855439,10945899317198,10374555911200,9634691782111,9204549636409,8634962964476])
      (by decide) (by decide +kernel)))

private lemma floor18_5 : above (tests 27000 31000 1100000 0) 71000 85000 450000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 87)
      (ts := [14296779418973,13756946710026,12808728647807,12389381838407,11639387216235,10987005575141,10413302437984,9670148207297,9238012333376,8665738756094])
      (by decide) (by decide +kernel)))

private lemma floor18_6 : above (tests 27000 31000 1100000 0) 85000 100000 410000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 72)
      (ts := [14322650251723,13782511225507,12833334196523,12413403532073,11662149425206,11008481416549,10433532374539,9688651916727,9255475399640,8681804410491])
      (by decide) (by decide +kernel)))

private lemma floor18_7 : above (tests 27000 31000 1100000 0) 100000 125000 400000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 74)
      (ts := [14357791191423,13816938716186,12865938248300,12445001533933,11691704825590,11036065423437,10459282188465,9711949521749,9277333629366,8701766388795])
      (by decide) (by decide +kernel)))

private lemma floor18_8 : above (tests 27000 31000 1100000 0) 125000 150000 360000 :=
  (raise (by decide) (exclude (s := 96) (m := 15) (n := 77)
      (ts := [14376858903737,13835568532786,12883481464152,12461959311617,11707497100718,11050756640042,10472965911690,9724306742244,9288921036317,8712347458573])
      (by decide) (by decide +kernel)))

private lemma floor18_9 : above (tests 27000 31000 1100000 0) 150000 190000 370000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 80)
      (ts := [15092898456316,14537173939879,13557337009885,13122565601318,12342921220036,11662746387415,11063199286974,10284816768057,9831380963085,9230081537410])
      (by decide) (by decide +kernel)))

private lemma floor18_10 : above (tests 27000 31000 1100000 0) 190000 240000 380000 :=
  (raise (by decide) (exclude (s := 88) (m := 12) (n := 72)
      (ts := [15116733425491,14560792003510,13580225877981,13145015914590,12364447875510,11683353094805,11082927476328,10303332421501,9849161230765,9246861616794])
      (by decide) (by decide +kernel)))

private lemma floor18_11 : above (tests 27000 31000 1100000 0) 240000 300000 390000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 82)
      (ts := [15110739666456,14554513958290,13573437093863,13138015950559,12357118889007,11675805931844,11075250814975,10295582504007,9841419074209,9239186124021])
      (by decide) (by decide +kernel)))

private lemma floor18_12 : above (tests 27000 31000 1100000 0) 300000 400000 450000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 88)
      (ts := [15113737663797,14557401607051,13576065380733,13140514577382,12359377141808,11677854958450,11077120631793,10297230802818,9842945096565,9240558162469])
      (by decide) (by decide +kernel)))

private lemma floor18_13 : above (tests 27000 31000 1100000 0) 400000 500000 480000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 92)
      (ts := [15114874016327,14558517109210,13577106320853,13141513274196,12360293420389,11678696663802,11077896907874,10297924462638,9843592345739,9241146119451])
      (by decide) (by decide +kernel)))

private lemma floor18_14 : above (tests 27000 31000 1100000 0) 500000 570000 490000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 95)
      (ts := [15115350411580,14558982469611,13577538725535,13141927935707,12360674171967,11679047139967,11078220953944,10298215161645,9843864276834,9241393999628])
      (by decide) (by decide +kernel)))

private lemma floor18_15 : above (tests 27000 31000 1100000 0) 570000 630000 520000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 93)
      (ts := [15115390985328,14559015775406,13577558041766,13141941273923,12360677834662,11679043743045,11078212484511,10298201676117,9843848633346,9241376281283])
      (by decide) (by decide +kernel)))

private lemma floor18_16 : above (tests 27000 31000 1100000 0) 630000 680000 530000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 104)
      (ts := [15115520670329,14559141894558,13577674508126,13142052757179,12360780018967,11679137796141,11078299528543,10298279953719,9843921999443,9241443362341])
      (by decide) (by decide +kernel)))

private lemma floor18_17 : above (tests 27000 31000 1100000 0) 680000 750000 570000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 97)
      (ts := [15115303858157,14558948098230,13577514522762,13141905639333,12360653433271,11679026911402,11078201051622,10298195861133,9843845487430,9241376086991])
      (by decide) (by decide +kernel)))

private lemma floor18_18 : above (tests 27000 31000 1100000 0) 750000 850000 630000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 98)
      (ts := [15115565842021,14559183944471,13577708650483,13142083160658,12360804077455,11679156991693,11078315052835,10298291565072,9843931742872,9241451042983])
      (by decide) (by decide +kernel)))

private lemma floor18_19 : above (tests 27000 31000 1100000 0) 850000 1000000 720000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 104)
      (ts := [15115062557021,14558698160873,13577255832739,13141645837031,12360395696747,11678774828320,11077956514965,10297964097317,9843622439553,9241165752472])
      (by decide) (by decide +kernel)))

private lemma floor18_20 : above (tests 27000 31000 1100000 0) 1000000 1100000 740000 :=
  (raise (by decide) (exclude (s := 88) (m := 15) (n := 107)
      (ts := [15115439628963,14559058270780,13577584994760,13141961130201,12360686219654,11679044016721,11078207206317,10298191293075,9843836248292,9241362176684])
      (by decide) (by decide +kernel)))

private lemma levels18 : Levels (tests 27000 31000 1100000 0) 1100000 33000 steps18 := by
  refine .bare (by decide) (by decide) ?_
  refine .bare (by decide) (by decide) ?_
  refine .extra (by decide) (by decide) floor18_2 ?_
  refine .extra (by decide) (by decide) floor18_3 ?_
  refine .extra (by decide) (by decide) floor18_4 ?_
  refine .extra (by decide) (by decide) floor18_5 ?_
  refine .extra (by decide) (by decide) floor18_6 ?_
  refine .extra (by decide) (by decide) floor18_7 ?_
  refine .extra (by decide) (by decide) floor18_8 ?_
  refine .extra (by decide) (by decide) floor18_9 ?_
  refine .extra (by decide) (by decide) floor18_10 ?_
  refine .extra (by decide) (by decide) floor18_11 ?_
  refine .extra (by decide) (by decide) floor18_12 ?_
  refine .extra (by decide) (by decide) floor18_13 ?_
  refine .extra (by decide) (by decide) floor18_14 ?_
  refine .extra (by decide) (by decide) floor18_15 ?_
  refine .extra (by decide) (by decide) floor18_16 ?_
  refine .extra (by decide) (by decide) floor18_17 ?_
  refine .extra (by decide) (by decide) floor18_18 ?_
  refine .extra (by decide) (by decide) floor18_19 ?_
  refine .extra (by decide) (by decide) floor18_20 ?_
  exact .nil

private lemma block18 : Block 27000 31000 1100000 0 :=
  block (by decide) (by decide) (by decide) levels18 var18 disk18
    (by norm_num [read,scale]) (by norm_num [read,scale,score])

theorem range8 : Span 27000 31000 := by
  apply span
  apply Block.expand (B := 1100000)
  · exact (raise (by decide) (exclude (s := 88) (m := 14) (n := 90)
      (ts := [15132497376097,14576530592806,13595632844582,13160192184373,12379118988588,11697504830161,11096565613150,10316221416078,9861565805453,9258561650956])
      (by decide) (by decide +kernel)))
  exact block18

end HawkingRadiation.Uniform.ColdBox
