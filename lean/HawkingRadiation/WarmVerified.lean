import HawkingRadiation.WarmCert

/-!
The 31 closed intervals covering 0.11 to 0.17. Each witness contains
the two temperature endpoints in ten-millionths, a panel count, a lower
bound for the threshold logarithm, and eight one-sided log-amplitude bounds.
All numerical decisions below reduce in the Lean kernel.
-/
namespace HawkingRadiation.Uniform.Warm
open Set

private def RangeOK (a b : ℕ) : Prop :=
  ∀ e : Exterior, e.τ ∈ Icc (temp a) (temp b) → 1+e.τ/8 < luminosity (exteriorSpectrum e)

private lemma RangeOK.join {a b c : ℕ} (h : RangeOK a b) (g : RangeOK b c) :
    RangeOK a c := by
  intro e he
  rcases le_total e.τ (temp b) with h'|h'
  · exact h e ⟨he.1,h'⟩
  · exact g e ⟨h',he.2⟩

private lemma checked {a n b c : ℕ} {ts : List ℕ}
    (ht : test a n b c ts = true) (ha : 0 < a) (hn : 2 ≤ n) (hb : b ≤ 10000000) :
    RangeOK a b := fun _ h => test_ok ha hn hb ht h

section
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private lemma witness0 : test 1100000 657 1102816 94301968959607
    [10821174699152,9875955905019,9076272975804,8391435852865,
     7531582453361,6825860600254,6237025130059,5589441342622] = true := by decide +kernel

private lemma witness1 : test 1102816 611 1105915 94245846198917
    [10802660616429,9858469764629,9059741658360,8375787103509,
     7517129650937,6812464360775,6224563031502,5578062045930] = true := by decide +kernel

private lemma witness2 : test 1105915 567 1109326 94184254657486
    [10782379159463,9839316723811,9041636425142,8358650112700,
     7501304308085,6797797441632,6210920049266,5565605660213] = true := by decide +kernel

private lemma witness3 : test 1109326 526 1113086 94116580372294
    [10760129899864,9818308080518,9021779385135,8339856915393,
     7483951811538,6781716934562,6195963556012,5551951398968] = true := by decide +kernel

private lemma witness4 : test 1113086 486 1117223 94042384290143
    [10735780015387,9795319447212,9000053813830,8319297737691,
     7464971621160,6764130294775,6179607959062,5537021600708] = true := by decide +kernel

private lemma witness5 : test 1117223 449 1121781 93960955113663
    [10709104453439,9770139083349,8976260230042,8296784341022,
     7444190599751,6744877602613,6161704931369,5520681270270] = true := by decide +kernel

private lemma witness6 : test 1121781 415 1126813 93871441250333
    [10679840411062,9742520027117,8950166204673,8272097583088,
     7421407398549,6723773038378,6142082242340,5502773772629] = true := by decide +kernel

private lemma witness7 : test 1126813 382 1132359 93773245785075
    [10647818522019,9712304182766,8921623807368,8245098695421,
     7396495337460,6700700314960,6120632587554,5483201991371] = true := by decide +kernel

private lemma witness8 : test 1132359 352 1138486 93665320940044
    [10612708345499,9679180988828,8890340739917,8215512091659,
     7369201223635,6675425789649,6097139433740,5461769027969] = true := by decide +kernel

private lemma witness9 : test 1138486 323 1145243 93546970300058
    [10574321135415,9642974915676,8856153299704,8183184654974,
     7339385803103,6647822034273,6071485506066,5438369048843] = true := by decide +kernel

private lemma witness10 : test 1145243 297 1152718 93416854491041
    [10532240343950,9603294846273,8818693683215,8147769873649,
     7306731033962,6617595806331,6043399224156,5412755287109] = true := by decide +kernel

private lemma witness11 : test 1152718 272 1160975 93274103744870
    [10486236046058,9559927488285,8777763410108,8109082467365,
     7271068840240,6584593632561,6012739598222,5384800760265] = true := by decide +kernel

private lemma witness12 : test 1160975 249 1170106 93117420271398
    [10435927486529,9512517030485,8733029271898,8066809665153,
     7232113491874,6548553085618,5979264374023,5354286124157] = true := by decide +kernel

private lemma witness13 : test 1170106 228 1180222 92945256003817
    [10380871266460,9460649537203,8684103956206,8020588173058,
     7189533401635,6509169841468,5942692787547,5320957327636] = true := by decide +kernel

private lemma witness14 : test 1180222 209 1191459 92755735000176
    [10320528888203,9403822611336,8630517635413,7969977506285,
     7142926764722,6466075306467,5902684911299,5284506909558] = true := by decide +kernel

private lemma witness15 : test 1191459 190 1203885 92548230583835
    [10254813977747,9341962280460,8572206529079,7914922299634,
     7092248243863,6419231819356,5859209035884,5244909167598] = true := by decide +kernel

private lemma witness16 : test 1203885 174 1217724 92319636278835
    [10182778137753,9274180145615,8508336982288,7854638667107,
     7036780154422,6367979040313,5811654671116,5201610445458] = true := by decide +kernel

private lemma witness17 : test 1217724 158 1233070 92069167237901
    [10104357037202,9200427008161,8438871751735,7789098844666,
     6976505453624,6312307591997,5760017956434,5154611943662] = true := by decide +kernel

private lemma witness18 : test 1233070 144 1250164 91793812277162
    [10018694002495,9119904611916,8363065226120,7717604570226,
     6910788147894,6251634792800,5703762104836,5103428714124] = true := by decide +kernel

private lemma witness19 : test 1250164 131 1269218 91491287875561
    [9925259839779,9032128600309,8280472030297,7639744459299,
     6839260102700,6185628291808,5642584689754,5047791188001] = true := by decide +kernel

private lemma witness20 : test 1269218 119 1290479 91159037785695
    [9823468893227,8936562694327,8190598881161,7555062757684,
     6761513353639,6113919688851,5576150410755,4987400422239] = true := by decide +kernel

private lemma witness21 : test 1290479 108 1314237 90794181749420
    [9712667918279,8832610026835,8092897804954,7463054014866,
     6677096390184,6036101949454,5504089316311,4921927065450] = true := by decide +kernel

private lemma witness22 : test 1314237 98 1340843 90393336718584
    [9592108591456,8719587668061,7986742441194,7363140960913,
     6585494068852,5951711037474,5425979902671,4850996100982] = true := by decide +kernel

private lemma witness23 : test 1340843 88 1370460 89956378133198
    [9462162384728,8597870067681,7872505303371,7255690874396,
     6487062029485,5861088548299,5342148798623,4774914189704] = true := by decide +kernel

private lemma witness24 : test 1370460 80 1403792 89475764201718
    [9320764845219,8465539895980,7748400568172,7139035352188,
     6380285101309,5762849494205,5251322394841,4692532818491] = true := by decide +kernel

private lemma witness25 : test 1403792 72 1441110 88951034131691
    [9168449890336,8323136444454,7614965070686,7013703619793,
     6265675303612,5657485104184,5153969827853,4604291773474] = true := by decide +kernel

private lemma witness26 : test 1441110 65 1483059 88377170199615
    [9004139382426,8169679023108,7471301812206,6878870816209,
     6142498406090,5544335161343,5049492124550,4509658687988] = true := by decide +kernel

private lemma witness27 : test 1483059 59 1530514 87747234597348
    [8826421606816,8003887590827,7316242887702,6733465067714,
     6009802449397,5422545086108,4937114947583,4407946179892] = true := by decide +kernel

private lemma witness28 : test 1530514 53 1583881 87061743845178
    [8636382697689,7826829481080,7150828379533,6578494438435,
     5868543561294,5293018428748,4817691083713,4299944044580] = true := by decide +kernel

private lemma witness29 : test 1583881 47 1643278 86325446582927
    [8436148521224,7640531766826,6976987659128,6415794101290,
     5720424763605,5157338261295,4692695745301,4187000959323] = true := by decide +kernel

private lemma witness30 : test 1643278 43 1700000 85646742110084
    [8220011760457,7439699690872,6789793256764,6240763378154,
     5561270346813,5011688776397,4558620361565,4065952852883] = true := by decide +kernel

end

private theorem cover : RangeOK 1100000 1700000 := by
  have h0 := checked witness0 (by decide) (by decide) (by decide)
  have h1 := checked witness1 (by decide) (by decide) (by decide)
  have h2 := checked witness2 (by decide) (by decide) (by decide)
  have h3 := checked witness3 (by decide) (by decide) (by decide)
  have h4 := checked witness4 (by decide) (by decide) (by decide)
  have h5 := checked witness5 (by decide) (by decide) (by decide)
  have h6 := checked witness6 (by decide) (by decide) (by decide)
  have h7 := checked witness7 (by decide) (by decide) (by decide)
  have h8 := checked witness8 (by decide) (by decide) (by decide)
  have h9 := checked witness9 (by decide) (by decide) (by decide)
  have h10 := checked witness10 (by decide) (by decide) (by decide)
  have h11 := checked witness11 (by decide) (by decide) (by decide)
  have h12 := checked witness12 (by decide) (by decide) (by decide)
  have h13 := checked witness13 (by decide) (by decide) (by decide)
  have h14 := checked witness14 (by decide) (by decide) (by decide)
  have h15 := checked witness15 (by decide) (by decide) (by decide)
  have h16 := checked witness16 (by decide) (by decide) (by decide)
  have h17 := checked witness17 (by decide) (by decide) (by decide)
  have h18 := checked witness18 (by decide) (by decide) (by decide)
  have h19 := checked witness19 (by decide) (by decide) (by decide)
  have h20 := checked witness20 (by decide) (by decide) (by decide)
  have h21 := checked witness21 (by decide) (by decide) (by decide)
  have h22 := checked witness22 (by decide) (by decide) (by decide)
  have h23 := checked witness23 (by decide) (by decide) (by decide)
  have h24 := checked witness24 (by decide) (by decide) (by decide)
  have h25 := checked witness25 (by decide) (by decide) (by decide)
  have h26 := checked witness26 (by decide) (by decide) (by decide)
  have h27 := checked witness27 (by decide) (by decide) (by decide)
  have h28 := checked witness28 (by decide) (by decide) (by decide)
  have h29 := checked witness29 (by decide) (by decide) (by decide)
  have h30 := checked witness30 (by decide) (by decide) (by decide)
  exact ((((((((((((((((((((((((((((((h0).join h1).join h2).join h3).join h4).join h5).join h6).join h7).join h8).join h9).join h10).join h11).join h12).join h13).join h14).join h15).join h16).join h17).join h18).join h19).join h20).join h21).join h22).join h23).join h24).join h25).join h26).join h27).join h28).join h29).join h30


theorem warm_gap (e : Exterior) (hτ : e.τ ∈ Icc 0.11 0.17) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  apply cover e
  norm_num [temp] at hτ ⊢
  exact hτ

end HawkingRadiation.Uniform.Warm

namespace HawkingRadiation.Uniform

theorem warm_exterior_011 (e : Exterior) (hτ : 0.11 ≤ e.τ) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  rcases le_total e.τ 0.17 with h|h
  · exact Warm.warm_gap e ⟨hτ,h⟩
  · exact warm_exterior e h

end HawkingRadiation.Uniform
