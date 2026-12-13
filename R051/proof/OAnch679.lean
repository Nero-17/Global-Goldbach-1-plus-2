import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G679 and Blocks.VerifiedGroups.V679. -/
namespace Ideal.G679

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3663438193565436063,3707399451888221295,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,285690393063934211,95326794378596562,7856166567639004875235704⟩,
  ⟨1,5,553486649028925938,150996641489456759,7297762571409761881652774⟩,
  ⟨2,5,712388011139170113,170762564733312739,7162975399906151503891377⟩,
  ⟨2,6,1298183843072322957,268294260359839438,6740562032068943980728428⟩,
  ⟨2,7,2093651353095455075,393645241944293185,6401187189533067851007768⟩,
  ⟨2,8,3133822166983654706,549139825115536504,6149774105023898493787240⟩,
  ⟨2,9,4454075790257802757,736479664801855901,5969114907967981012740860⟩,
  ⟨2,10,6031418829524263606,954053804140482564,5812878071091973269204910⟩,
  ⟨2,11,7912574647788108288,1203992097450377443,5692308362136034224193624⟩,
  ⟨2,12,10090349949564884429,1485706279975948505,5591016365406239639634969⟩,
  ⟨2,13,12554289198238492223,1798686846490252200,5500737003946907178489920⟩,
  ⟨2,14,15328877723790041645,2143798327821490355,5423689940749045035172269⟩,
  ⟨3,13,21004842551913604226,2621944492548307504,5316884006960449318321150⟩,
  ⟨3,14,25885237398159206271,3161231810064382432,5221283593438098013593383⟩,
  ⟨3,15,31373521482049727917,3755124218196259584,5140336442344187188483788⟩,
  ⟨4,15,56274169512632844806,5856715157607490318,5068122547297304442294506⟩,
  ⟨5,15,99978296288908653089,9142780887339673058,5032922795632765234495582⟩,
  ⟨6,15,176446755127356610375,14270170993951116894,5016754314098138282234531⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8672939473,156387676⟩,
  ⟨35,66,17,.progression 14,8386995202,146760949⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7626443573,122595120⟩,
  ⟨70,72,17,.progression 14,7190432714,109743232⟩,
  ⟨72,75,17,.progression 14,6992742029,104192767⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6456594655,89858710⟩,
  ⟨79,80,17,.progression 14,6143710403,82030329⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5724836911,72076926⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 13,5249892743,61536779⟩,
  ⟨84,85,17,.progression 12,9985394978,112336598⟩,
  ⟨85,86,17,.progression 11,9428917863,101027857⟩,
  ⟨86,87,17,.progression 11,4505005273,46446260⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87568899020 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7890581552,72688903⟩,
  ⟨90,91,17,.progression 9,3714220340,32493180⟩,
  ⟨91,92,17,.progression 9,3659966370,31617377⟩,
  ⟨92,93,17,.progression 8,6784951977,54960966⟩,
  ⟨93,94,17,.progression 8,3241360588,25261178⟩,
  ⟨94,95,16,.progression 8,3122328188,23590894⟩,
  ⟨95,96,16,.progression 7,5987972284,43677231⟩,
  ⟨96,97,16,.progression 7,5653899706,39285939⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10440751746,67968184⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2411919276,14710169⟩,
  ⟨129,130,16,.progression 6,6748539828,38887821⟩,
  ⟨130,131,16,.progression 5,6427266353,35578698⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66564478748 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2028795492,10728243⟩,
  ⟨132,133,16,.progression 5,3918297656,20135293⟩,
  ⟨133,134,16,.progression 5,5612694420,27788347⟩,
  ⟨134,135,16,.progression 5,3613627866,17400856⟩,
  ⟨135,136,16,.progression 5,1739011635,8127105⟩,
  ⟨136,137,16,.progression 4,6537334432,29069996⟩,
  ⟨137,138,16,.progression 4,1541126250,6533985⟩,
  ⟨138,139,16,.progression 4,4445766404,18272774⟩,
  ⟨139,140,16,.progression 4,4257807613,16923990⟩,
  ⟨140,141,16,.progression 4,4049701506,15500493⟩,
  ⟨141,142,16,.progression 3,3873991883,14320182⟩,
  ⟨142,143,16,.progression 3,3683736255,13071982⟩,
  ⟨143,144,16,.progression 3,4687260817,16028323⟩,
  ⟨144,145,16,.progression 3,5570486186,18321136⟩,
  ⟨145,146,16,.progression 3,3163556451,9986176⟩,
  ⟨146,147,16,.progression 2,3052319344,9351492⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62027074583 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,16,.progression 2,2911864022,8580363⟩,
  ⟨148,149,15,.progression 2,2770645604,7844356⟩,
  ⟨149,150,15,.progression 1,4430131131,12141303⟩,
  ⟨150,151,15,.progression 1,5057554920,13323982⟩,
  ⟨151,152,15,.progression 1,3996310166,10105909⟩,
  ⟨152,153,15,.progression 1,3833595124,9397577⟩,
  ⟨153,154,15,.progression 1,2919046233,6904217⟩,
  ⟨154,155,15,.progression 1,4164837777,9513086⟩,
  ⟨155,156,15,.progression 0,2667066346,5901753⟩,
  ⟨156,157,15,.progression 0,4418377112,9362400⟩,
  ⟨157,158,15,.progression 0,3019575742,6184566⟩,
  ⟨158,159,15,.progression 0,3476043468,6901150⟩,
  ⟨159,160,15,.progression 0,3306010028,6329395⟩,
  ⟨160,161,15,.progression 0,3675017375,6802781⟩,
  ⟨161,162,15,.progression 0,4500046740,8062820⟩,
  ⟨162,163,15,.progression 21,3806445581,6584107⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59086507134 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2731296235,4560979⟩,
  ⟨192,193,15,.progression 21,3466633298,5572305⟩,
  ⟨193,194,15,.progression 21,3312217409,5144983⟩,
  ⟨194,195,15,.progression 21,3584974237,5413455⟩,
  ⟨195,196,15,.progression 21,2262853759,3288670⟩,
  ⟨196,197,15,.progression 21,5020706239,7054896⟩,
  ⟨197,198,15,.progression 21,3076126780,4192071⟩,
  ⟨198,199,15,.progression 21,4245969052,5629785⟩,
  ⟨199,200,15,.progression 21,3102495968,3995490⟩,
  ⟨200,201,15,.progression 21,2971534289,3740596⟩,
  ⟨201,202,14,.progression 21,3113574741,3830791⟩,
  ⟨202,256,14,.progression 21,2973111470,3586995⟩,
  ⟨256,257,14,.progression 20,3867852095,4573137⟩,
  ⟨257,258,14,.progression 20,2715933533,3122923⟩,
  ⟨258,260,14,.progression 20,3517760659,3920321⟩,
  ⟨260,261,14,.progression 20,3801208818,4122426⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53835998405 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2774365962,2934846⟩,
  ⟨262,264,14,.progression 20,2846259206,2939632⟩,
  ⟨264,265,14,.progression 20,4469271128,4522484⟩,
  ⟨265,266,14,.progression 20,2774206297,2751244⟩,
  ⟨266,267,14,.progression 20,3176524551,3097388⟩,
  ⟨267,269,14,.progression 20,2523240959,2423808⟩,
  ⟨269,270,14,.progression 20,3382844176,3212563⟩,
  ⟨270,271,14,.progression 20,3372813765,3169320⟩,
  ⟨271,273,14,.progression 20,3229097338,3012940⟩,
  ⟨273,274,14,.progression 20,3355228174,3114002⟩,
  ⟨274,275,14,.progression 19,3069313161,2829133⟩,
  ⟨275,277,14,.progression 19,3062393451,2773606⟩,
  ⟨277,278,14,.progression 19,3042673243,2711188⟩,
  ⟨278,279,14,.progression 19,3023459974,2658039⟩,
  ⟨279,281,14,.progression 19,3324771391,2888798⟩,
  ⟨281,282,14,.progression 19,2758562812,2376840⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50232441419 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3240223484,2773657⟩,
  ⟨283,284,14,.progression 19,3003409288,2561159⟩,
  ⟨284,286,14,.progression 19,3062417052,2607626⟩,
  ⟨286,287,14,.progression 19,3364862281,2867860⟩,
  ⟨287,288,14,.progression 19,2874175742,2458366⟩,
  ⟨288,290,14,.progression 19,3237029798,2784599⟩,
  ⟨290,291,14,.progression 19,2556910828,2217147⟩,
  ⟨291,320,13,.progression 19,3409372109,2987855⟩,
  ⟨320,322,13,.progression 19,2831254469,2515724⟩,
  ⟨322,323,13,.progression 19,2848039108,2568876⟩,
  ⟨323,325,13,.progression 19,3372018951,3096013⟩,
  ⟨325,326,13,.progression 19,3279092917,3074457⟩,
  ⟨326,327,13,.progression 19,3079649339,2950245⟩,
  ⟨327,328,12,.progression 19,2890391322,2835995⟩,
  ⟨328,330,11,.progression 19,2928937733,2948730⟩,
  ⟨330,331,11,.progression 19,2952785697,3060147⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 48974878574 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2869951147,3066689⟩,
  ⟨332,334,11,.progression 19,3266537728,3600415⟩,
  ⟨334,335,10,.progression 19,3033051586,3454748⟩,
  ⟨335,336,10,.progression 19,2941734206,3469332⟩,
  ⟨336,340,10,.progression 19,2851758290,3487433⟩,
  ⟨340,341,10,.progression 19,3242835659,4111704⟩,
  ⟨341,345,10,.progression 19,3100943831,4083040⟩,
  ⟨345,349,9,.progression 19,2782301918,3810859⟩,
  ⟨349,352,9,.progression 19,3007573345,4284593⟩,
  ⟨352,384,9,.progression 19,3043003945,4512242⟩,
  ⟨384,389,9,.progression 19,2777333437,4300787⟩,
  ⟨389,394,9,.progression 19,3054339480,4923571⟩,
  ⟨394,398,8,.progression 19,3088528674,5205276⟩,
  ⟨398,402,8,.progression 19,3090571474,5440951⟩,
  ⟨402,407,8,.progression 19,3031910073,5581926⟩,
  ⟨407,411,8,.progression 19,2802496375,5385966⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48053590700 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,2992212747,6017380⟩,
  ⟨418,452,8,.progression 19,2842665902,5971823⟩,
  ⟨452,458,7,.progression 19,3135461748,6900460⟩,
  ⟨458,463,7,.progression 19,2827943570,6519708⟩,
  ⟨463,470,7,.progression 19,2886745511,6968132⟩,
  ⟨470,475,7,.progression 19,3241249775,8201322⟩,
  ⟨475,482,7,.progression 18,2915800689,7717818⟩,
  ⟨482,516,7,.progression 18,2964777973,8206803⟩,
  ⟨516,522,7,.progression 18,2889776574,8357253⟩,
  ⟨522,528,7,.progression 18,2912792248,8804462⟩,
  ⟨528,533,6,.progression 18,3201343334,10137306⟩,
  ⟨533,540,6,.geometry,2810222362,8720186⟩,
  ⟨540,546,6,.geometry,2873480982,8459142⟩,
  ⟨546,581,6,.geometry,3006487153,8389793⟩,
  ⟨581,589,6,.geometry,3006920846,7953103⟩,
  ⟨589,596,6,.geometry,2939857387,7366474⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47572429966 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3048148892,7244214⟩,
  ⟨604,611,5,.geometry,2996592394,6761162⟩,
  ⟨611,647,5,.geometry,2875158994,6147242⟩,
  ⟨647,654,5,.geometry,2928093893,5938282⟩,
  ⟨654,662,5,.geometry,2882972447,5546215⟩,
  ⟨662,674,5,.geometry,3063078305,5583159⟩,
  ⟨674,716,5,.geometry,2949843545,5092965⟩,
  ⟨716,728,5,.geometry,3024343566,4944605⟩,
  ⟨728,769,5,.geometry,2972776975,4604667⟩,
  ⟨769,782,5,.geometry,2934950534,4302022⟩,
  ⟨782,795,4,.geometry,3062949714,4253562⟩,
  ⟨795,837,4,.geometry,2968068971,3909309⟩,
  ⟨837,852,4,.geometry,2980470922,3720837⟩,
  ⟨852,866,4,.geometry,2986165389,3531464⟩,
  ⟨866,910,4,.geometry,2974438956,3332428⟩,
  ⟨910,924,4,.geometry,2965314655,3146741⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47691427026 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3064910919,3080573⟩,
  ⟨968,981,4,.geometry,3009285038,2862513⟩,
  ⟨981,1024,4,.geometry,3056663950,2751089⟩,
  ⟨1024,1037,4,.geometry,2962723673,2524319⟩,
  ⟨1037,1051,3,.geometry,3117944303,2512082⟩,
  ⟨1051,1097,3,.geometry,2988866400,2282842⟩,
  ⟨1097,1155,3,.geometry,2970748770,2150671⟩,
  ⟨1155,1182,3,.geometry,3073997684,2107180⟩,
  ⟨1182,1238,3,.geometry,3048353652,1979353⟩,
  ⟨1238,1291,3,.geometry,3073059549,1890336⟩,
  ⟨1291,1345,3,.geometry,3024627262,1761092⟩,
  ⟨1345,1372,3,.geometry,3122800403,1720700⟩,
  ⟨1372,1377,3,.geometry,3059355762,1594001⟩,
  ⟨1377,1410,3,.geometry,3047104719,1502844⟩,
  ⟨1410,1415,2,.geometry,3123505431,1458149⟩,
  ⟨1415,1420,2,.geometry,3045415649,1348345⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 48822889253 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3127517368,1312238⟩,
  ⟨1425,1429,2,.geometry,3056709089,1215531⟩,
  ⟨1429,1433,2,.geometry,3051380794,1149391⟩,
  ⟨1433,1439,2,.geometry,3153659925,1125022⟩,
  ⟨1439,1443,2,.geometry,3165810619,1069431⟩,
  ⟨1443,1476,1,.geometry,3125997313,999869⟩,
  ⟨1476,1480,1,.geometry,3117048824,944384⟩,
  ⟨1480,1485,1,.geometry,3083569891,884408⟩,
  ⟨1485,1490,1,.geometry,3109109173,844735⟩,
  ⟨1490,1495,1,.geometry,3171601999,815152⟩,
  ⟨1495,1499,1,.geometry,3175557851,772244⟩,
  ⟨1499,1539,1,.geometry,3118749549,717214⟩,
  ⟨1539,1544,1,.geometry,3189418498,693819⟩,
  ⟨1544,1549,1,.geometry,3199689875,657847⟩,
  ⟨1549,1554,1,.geometry,3207148757,623119⟩,
  ⟨1554,1600,0,.geometry,3191647526,585559⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50259027014 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3242099213,563637⟩,
  ⟨1605,1610,0,.geometry,3212918656,529158⟩,
  ⟨1610,1615,0,.geometry,3214291802,501117⟩,
  ⟨1615,1666,0,.geometry,3245939020,479095⟩,
  ⟨1666,1671,0,.geometry,3263746046,455906⟩,
  ⟨1671,1676,0,.geometry,3239975405,428154⟩,
  ⟨1676,1729,0,.geometry,3290812985,411375⟩,
  ⟨1729,1734,0,.geometry,3280414461,387748⟩,
  ⟨1734,1739,0,.geometry,3302579959,368959⟩,
  ⟨1739,1795,0,.geometry,3304720475,348889⟩,
  ⟨1795,1800,0,.geometry,3313088322,330376⟩,
  ⟨1800,1856,0,.geometry,3334415318,313907⟩,
  ⟨1856,1861,0,.geometry,3328486934,295853⟩,
  ⟨1861,1920,0,.geometry,3398326251,285022⟩,
  ⟨1920,1925,21,.geometry,3425880362,271391⟩,
  ⟨1925,1985,21,.geometry,3367264413,252658⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 52771182867 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3418911433,242876⟩,
  ⟨1991,2051,21,.geometry,3403286651,228796⟩,
  ⟨2051,2058,21,.geometry,3441600363,218918⟩,
  ⟨2058,2122,21,.geometry,3466941155,208576⟩,
  ⟨2122,2129,21,.geometry,1582329182,91313⟩,
  ⟨2129,2180,21,.off,1832432994,0⟩,
  ⟨2180,2184,21,.off,3475384565,0⟩,
  ⟨2184,2244,21,.off,3479745286,0⟩,
  ⟨2244,2306,21,.off,3490859444,0⟩,
  ⟨2306,2369,21,.off,3547401242,0⟩,
  ⟨2369,2433,21,.off,3535402284,0⟩,
  ⟨2433,2497,21,.off,3554981494,0⟩,
  ⟨2497,2561,21,.off,3576004279,0⟩,
  ⟨2561,2625,21,.off,3590805615,0⟩,
  ⟨2625,2689,21,.off,3635761070,0⟩,
  ⟨2689,2754,21,.off,3666037923,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 52698875459 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3695323445,0⟩,
  ⟨2819,2884,21,.off,3730350428,0⟩,
  ⟨2884,3009,21,.off,3735090684,0⟩,
  ⟨3009,3076,21,.off,3788630591,0⟩,
  ⟨3076,3203,21,.off,3850077995,0⟩,
  ⟨3203,3328,21,.off,3872391384,0⟩,
  ⟨3328,3396,21,.off,3897221657,0⟩,
  ⟨3396,3530,21,.off,3967328216,0⟩,
  ⟨3530,3531,21,.off,3992700679,0⟩,
  ⟨3531,3532,20,.off,4073742183,0⟩,
  ⟨3532,3534,20,.off,4067425260,0⟩,
  ⟨3534,3535,20,.off,4120880910,0⟩,
  ⟨3535,3536,20,.off,4138075517,0⟩,
  ⟨3536,3538,20,.off,4188342517,0⟩,
  ⟨3538,3539,20,.off,4211275222,0⟩,
  ⟨3539,3541,20,.off,4223592046,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 63552448734 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4287369366,0⟩,
  ⟨3542,3543,20,.off,4307564709,0⟩,
  ⟨3543,3544,20,.off,1266757640,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9861691715 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154133377768 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87568899020) (y := 66564478748) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121113581717 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62027074583) (y := 59086507134) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275246959485 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154133377768) (y := 121113581717) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104068439824 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53835998405) (y := 50232441419) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 97028469274 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 48974878574) (y := 48053590700) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 201096909098 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104068439824) (y := 97028469274) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476343868583 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275246959485) (y := 201096909098) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95263856992 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47572429966) (y := 47691427026) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 99081916267 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 48822889253) (y := 50259027014) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 194345773259 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95263856992) (y := 99081916267) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 105470058326 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 52771182867) (y := 52698875459) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 73414140449 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 63552448734) (y := 9861691715) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 178884198775 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 105470058326) (y := 73414140449) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 373229972034 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 194345773259) (y := 178884198775) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 849573840617 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476343868583) (y := 373229972034) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 149843779891 ≤ params.sharpMainLo - ticks 849573840617 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 149843779891 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 849573840617) (amount := 149843779891)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G679
