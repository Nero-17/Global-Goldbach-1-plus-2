import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G681 and Blocks.VerifiedGroups.V681. -/
namespace Ideal.G681

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3751888245310879950,3796910904254610509,59,6315493⟩
def heads : Array DesignQuote := #[
  ⟨1,4,282302759844186211,94196437145839031,7856166567532541022362171⟩,
  ⟨1,5,546923566052294113,149206167500036366,7297762571310865312439370⟩,
  ⟨2,5,703940722275554873,168737712210065981,7162975399809081520389039⟩,
  ⟨2,6,1282790358421823254,265112905530045974,6740562031977598386374161⟩,
  ⟨2,7,2068825447146800695,388977511855676825,6401187189446321338533148⟩,
  ⟨2,8,3096662219432531096,542628285761246397,6149774104940559038101604⟩,
  ⟨2,9,4401260660950041508,727746704448848003,5969114907887089783427465⟩,
  ⟨2,10,5959900027217787055,942740913310785617,5812878071013199303504931⟩,
  ⟨2,11,7818749649246200423,1189715511476754139,5692308362058894174430224⟩,
  ⟨2,12,9970701527522353898,1468089209662492493,5591016365330472261408541⟩,
  ⟨2,13,12405424104102680007,1777358544204944359,5500737003872363232655508⟩,
  ⟨2,14,15147112369064454997,2118377794578733906,5423689940675545202536071⟩,
  ⟨3,13,20755773265967435031,2590854242001644913,5316884006888396880050001⟩,
  ⟨3,14,25578297815534780143,3123746848315456112,5221283593367341116636469⟩,
  ⟨3,15,31001503429566529922,3710597054059350916,5140336442274527257268422⟩,
  ⟨4,15,55606886853720450640,5787267943088665588,5068122547228623126976792⟩,
  ⟨5,15,98792782870101063890,9034368466982001651,5032922795564560933145194⟩,
  ⟨6,15,174354501079155706640,14100959482110736781,5016754314030153090143662⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8672662440,156314475⟩,
  ⟨35,66,17,.progression 14,8386717556,146687438⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7626164261,122520753⟩,
  ⟨70,72,17,.progression 14,7190152388,109668340⟩,
  ⟨72,75,17,.progression 14,6992461199,104117618⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6456312429,89782842⟩,
  ⟨79,80,17,.progression 14,6143427305,81954012⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5724552566,72012765⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 13,5249606890,61471961⟩,
  ⟨84,85,17,.progression 12,9984821511,112229544⟩,
  ⟨85,86,17,.progression 11,9428342412,100944113⟩,
  ⟨86,87,17,.progression 11,4504716756,46404155⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87564045729 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 10,7889999889,72622023⟩,
  ⟨90,91,17,.progression 9,3713928468,32463943⟩,
  ⟨91,92,17,.progression 9,3659674230,31588086⟩,
  ⟨92,93,17,.progression 8,6784365082,54913682⟩,
  ⟨93,94,17,.progression 8,3241066348,25237404⟩,
  ⟨94,95,16,.progression 8,3122154751,23567012⟩,
  ⟨95,96,16,.progression 7,5987624472,43639754⟩,
  ⟨96,97,16,.progression 7,5653550629,39248201⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 7,10440050032,67891975⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2411742969,14695561⟩,
  ⟨129,130,16,.progression 6,6748008600,38843629⟩,
  ⟨130,131,16,.progression 5,6426733506,35546220⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66559156466 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2028617274,10717345⟩,
  ⟨132,133,16,.progression 5,3917940441,20113405⟩,
  ⟨133,134,16,.progression 5,5612157063,27755332⟩,
  ⟨134,135,16,.progression 5,3613268853,17378754⟩,
  ⟨135,136,16,.progression 5,1738831705,8116003⟩,
  ⟨136,137,16,.progression 4,6536611962,29038654⟩,
  ⟨137,138,16,.progression 4,1540944983,6526094⟩,
  ⟨138,139,16,.progression 4,4445221300,18248989⟩,
  ⟨139,140,16,.progression 4,4257261070,16900082⟩,
  ⟨140,141,16,.progression 4,4049153299,15476443⟩,
  ⟨141,142,16,.progression 3,3873442198,14304163⟩,
  ⟨142,143,16,.progression 3,3683184896,13055865⟩,
  ⟨143,144,16,.progression 3,4686523597,16006712⟩,
  ⟨144,145,16,.progression 3,5569561859,18293959⟩,
  ⟨145,146,16,.progression 3,3163000028,9969763⟩,
  ⟨146,147,16,.progression 2,3051761723,9341406⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62018725220 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,16,.progression 2,2911304831,8570219⟩,
  ⟨148,149,15,.progression 2,2770313976,7834151⟩,
  ⟨149,150,15,.progression 1,4429576949,12126640⟩,
  ⟨150,151,15,.progression 1,5056887786,13306278⟩,
  ⟨151,152,15,.progression 1,3995752339,10091059⟩,
  ⟨152,153,15,.progression 1,3833035824,9382651⟩,
  ⟨153,154,15,.progression 1,2918597393,6892204⟩,
  ⟨154,155,15,.progression 1,4164162390,9494958⟩,
  ⟨155,156,15,.progression 0,2666614945,5894388⟩,
  ⟨156,157,15,.progression 0,4417584441,9349424⟩,
  ⟨157,158,15,.progression 0,3019007979,6175246⟩,
  ⟨158,159,15,.progression 0,3475360381,6889909⟩,
  ⟨159,160,15,.progression 0,3305324801,6318085⟩,
  ⟨160,161,15,.progression 0,3674215537,6789507⟩,
  ⟨161,162,15,.progression 0,4499012680,8045653⟩,
  ⟨162,163,15,.progression 21,3805523588,6575528⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59076011740 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2730602846,4554508⟩,
  ⟨192,193,15,.progression 21,3465705965,5563623⟩,
  ⟨193,194,15,.progression 21,3311287470,5136251⟩,
  ⟨194,195,15,.progression 21,3583925567,5403584⟩,
  ⟨195,196,15,.progression 21,2262152296,3282045⟩,
  ⟨196,197,15,.progression 21,5019064435,7039339⟩,
  ⟨197,198,15,.progression 21,3075068227,4182010⟩,
  ⟨198,199,15,.progression 21,4244435782,5615171⟩,
  ⟨199,200,15,.progression 21,3101312828,3984177⟩,
  ⟨200,201,15,.progression 21,2970348034,3729224⟩,
  ⟨201,202,14,.progression 21,3112797052,3818209⟩,
  ⟨202,256,14,.progression 21,2972331460,3574343⟩,
  ⟨256,257,14,.progression 20,3866785216,4563312⟩,
  ⟨257,258,14,.progression 20,2715148968,3115679⟩,
  ⟨258,260,14,.progression 20,3516687258,3910379⟩,
  ⟨260,261,14,.progression 20,3799988575,4111091⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 53819224924 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2773430046,2926129⟩,
  ⟨262,264,14,.progression 20,2845248168,2930187⟩,
  ⟨264,265,14,.progression 20,4467605341,4506882⟩,
  ⟨265,266,14,.progression 20,2773116489,2741008⟩,
  ⟨266,267,14,.progression 20,3175212874,3085033⟩,
  ⟨267,269,14,.progression 20,2522144563,2413453⟩,
  ⟨269,270,14,.progression 20,3381304995,3197990⟩,
  ⟨270,271,14,.progression 20,3371196223,3153962⟩,
  ⟨271,273,14,.progression 20,3227475326,2997502⟩,
  ⟨273,274,14,.progression 20,3353453243,3097062⟩,
  ⟨274,275,14,.progression 19,3067607172,2818744⟩,
  ⟨275,277,14,.progression 19,3060608234,2762705⟩,
  ⟨277,278,14,.progression 19,3040808074,2699766⟩,
  ⟨278,279,14,.progression 19,3021514602,2646093⟩,
  ⟨279,281,14,.progression 19,3322519896,2874933⟩,
  ⟨281,282,14,.progression 19,2756606129,2364758⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50207067582 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3237808132,2758702⟩,
  ⟨283,284,14,.progression 19,3001062869,2546593⟩,
  ⟨284,286,14,.progression 19,3059912429,2592038⟩,
  ⟨286,287,14,.progression 19,3361969584,2849808⟩,
  ⟨287,288,14,.progression 19,2871579908,2442122⟩,
  ⟨288,290,14,.progression 19,3233967398,2765387⟩,
  ⟨290,291,14,.progression 19,2554377348,2201213⟩,
  ⟨291,320,13,.progression 19,3406419441,2965525⟩,
  ⟨320,322,13,.progression 19,2828679428,2496200⟩,
  ⟨322,323,13,.progression 19,2845327945,2548271⟩,
  ⟨323,325,13,.progression 19,3368652724,3070366⟩,
  ⟨325,326,13,.progression 19,3275651673,3048170⟩,
  ⟨326,327,13,.progression 19,3076263596,2924319⟩,
  ⟨327,328,12,.progression 19,2887657650,2810438⟩,
  ⟨328,330,11,.progression 19,2926682702,2921531⟩,
  ⟨330,331,11,.progression 19,2950398217,3031287⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 48930383014 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,11,.progression 19,2867514476,3037169⟩,
  ⟨332,334,11,.progression 19,3263630513,3565120⟩,
  ⟨334,335,10,.progression 19,3030700539,3420303⟩,
  ⟨335,336,10,.progression 19,2939340979,3434195⟩,
  ⟨336,340,10,.progression 19,2849322603,3451597⟩,
  ⟨340,341,10,.progression 19,3239932704,4068906⟩,
  ⟨341,345,10,.progression 19,3098032348,4040029⟩,
  ⟨345,349,9,.progression 19,2780062468,3770267⟩,
  ⟨349,352,9,.progression 19,3005035733,4238507⟩,
  ⟨352,384,9,.progression 19,3040312732,4463273⟩,
  ⟨384,389,9,.progression 19,2774751318,4253707⟩,
  ⟨389,394,9,.progression 19,3051367601,4869284⟩,
  ⟨394,398,8,.progression 19,3086003100,5147476⟩,
  ⟨398,402,8,.progression 19,3087920101,5380159⟩,
  ⟨402,407,8,.progression 19,3029179554,5519201⟩,
  ⟨407,411,8,.progression 19,2799853353,5325144⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48010944459 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,8,.progression 19,2989251411,5949107⟩,
  ⟨418,452,8,.progression 19,2839720111,5903788⟩,
  ⟨452,458,7,.progression 19,3132799126,6821541⟩,
  ⟨458,463,7,.progression 19,2825423517,6444884⟩,
  ⟨463,470,7,.progression 19,2884048373,6887913⟩,
  ⟨470,475,7,.progression 19,3238071694,8106634⟩,
  ⟨475,482,7,.progression 18,2912803050,7630673⟩,
  ⟨482,516,7,.progression 18,2961581228,8113699⟩,
  ⟨516,522,7,.progression 18,2886513445,8262048⟩,
  ⟨522,528,7,.progression 18,2909347527,8703780⟩,
  ⟨528,533,6,.progression 18,3198325900,10020975⟩,
  ⟨533,540,6,.geometry,2807444634,8725052⟩,
  ⟨540,546,6,.geometry,2870504636,8463862⟩,
  ⟨546,581,6,.geometry,3003222761,8394474⟩,
  ⟨581,589,6,.geometry,3003499528,7957540⟩,
  ⟨589,596,6,.geometry,2936352197,7370584⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 47522665692 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3045363656,7248256⟩,
  ⟨604,611,5,.geometry,2993723053,6764935⟩,
  ⟨611,647,5,.geometry,2872270243,6150672⟩,
  ⟨647,654,5,.geometry,2925010941,5941596⟩,
  ⟨654,662,5,.geometry,2879792944,5549310⟩,
  ⟨662,674,5,.geometry,3059537682,5586274⟩,
  ⟨674,716,5,.geometry,2946270582,5095807⟩,
  ⟨716,728,5,.geometry,3020505877,4947364⟩,
  ⟨728,769,5,.geometry,2968828524,4607236⟩,
  ⟨769,782,5,.geometry,2930868320,4304423⟩,
  ⟨782,795,4,.geometry,3059823670,4255935⟩,
  ⟨795,837,4,.geometry,2964894699,3911490⟩,
  ⟨837,852,4,.geometry,2977130213,3722913⟩,
  ⟨852,866,4,.geometry,2982657268,3533435⟩,
  ⟨866,910,4,.geometry,2970778379,3334287⟩,
  ⟨910,924,4,.geometry,2961492884,3148496⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 47637051364 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3060776057,3082291⟩,
  ⟨968,981,4,.geometry,3005034600,2864110⟩,
  ⟨981,1024,4,.geometry,3052145402,2752625⟩,
  ⟨1024,1037,4,.geometry,2958144268,2525728⟩,
  ⟨1037,1051,4,.geometry,3113606919,2513483⟩,
  ⟨1051,1097,3,.geometry,2985510016,2284116⟩,
  ⟨1097,1155,3,.geometry,2967254041,2151871⟩,
  ⟨1155,1182,3,.geometry,3070207818,2108356⟩,
  ⟨1182,1238,3,.geometry,3044418080,1980457⟩,
  ⟨1238,1291,3,.geometry,3068907290,1891391⟩,
  ⟨1291,1345,3,.geometry,3020349191,1762075⟩,
  ⟨1345,1372,3,.geometry,3118178373,1721661⟩,
  ⟨1372,1377,3,.geometry,3054616787,1594891⟩,
  ⟨1377,1410,3,.geometry,3042171987,1503683⟩,
  ⟨1410,1415,2,.geometry,3120263887,1458963⟩,
  ⟨1415,1420,2,.geometry,3042104065,1349097⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 48757233579 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3123953020,1312970⟩,
  ⟨1425,1429,2,.geometry,3053059878,1216209⟩,
  ⟨1429,1433,2,.geometry,3047564743,1150032⟩,
  ⟨1433,1439,2,.geometry,3149529723,1125649⟩,
  ⟨1439,1443,2,.geometry,3161470398,1070028⟩,
  ⟨1443,1476,1,.geometry,3122145997,1000427⟩,
  ⟨1476,1480,1,.geometry,3113026963,944911⟩,
  ⟨1480,1485,1,.geometry,3079403063,884901⟩,
  ⟨1485,1490,1,.geometry,3104713821,845206⟩,
  ⟨1490,1495,1,.geometry,3166908214,815607⟩,
  ⟨1495,1499,1,.geometry,3170641595,772675⟩,
  ⟨1499,1539,1,.geometry,3113699236,717614⟩,
  ⟨1539,1544,1,.geometry,3184020681,694206⟩,
  ⟨1544,1549,1,.geometry,3194029682,658214⟩,
  ⟨1549,1554,1,.geometry,3201221804,623466⟩,
  ⟨1554,1600,1,.geometry,3185598303,585886⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 50185405122 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3238123651,563951⟩,
  ⟨1605,1610,0,.geometry,3208792828,529453⟩,
  ⟨1610,1615,0,.geometry,3209968491,501397⟩,
  ⟨1615,1666,0,.geometry,3241368953,479362⟩,
  ⟨1666,1671,0,.geometry,3258937126,456160⟩,
  ⟨1671,1676,0,.geometry,3234980418,428393⟩,
  ⟨1676,1729,0,.geometry,3285507376,411604⟩,
  ⟨1729,1734,0,.geometry,3274884737,387965⟩,
  ⟨1734,1739,0,.geometry,3296760815,369164⟩,
  ⟨1739,1795,0,.geometry,3298636812,349084⟩,
  ⟨1795,1800,0,.geometry,3306717813,330561⟩,
  ⟨1800,1856,0,.geometry,3327720241,314082⟩,
  ⟨1856,1861,0,.geometry,3321513321,296018⟩,
  ⟨1861,1920,0,.geometry,3390898592,285181⟩,
  ⟨1920,1925,21,.geometry,3421508731,271543⟩,
  ⟨1925,1985,21,.geometry,3362765655,252799⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 52685312277 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3414129624,243011⟩,
  ⟨1991,2051,21,.geometry,3398304437,228923⟩,
  ⟨2051,2058,21,.geometry,3436328828,219040⟩,
  ⟨2058,2122,21,.geometry,3461386234,208692⟩,
  ⟨2122,2132,21,.geometry,2154471868,124042⟩,
  ⟨2132,2180,21,.off,1254622809,0⟩,
  ⟨2180,2184,21,.off,3469298618,0⟩,
  ⟨2184,2244,21,.off,3473377875,0⟩,
  ⟨2244,2306,21,.off,3484186991,0⟩,
  ⟨2306,2369,21,.off,3540321645,0⟩,
  ⟨2369,2433,21,.off,3528037174,0⟩,
  ⟨2433,2497,21,.off,3547255001,0⟩,
  ⟨2497,2561,21,.off,3567898814,0⟩,
  ⟨2561,2625,21,.off,3582321346,0⟩,
  ⟨2625,2689,21,.off,3626808451,0⟩,
  ⟨2689,2754,21,.off,3656634599,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 52596408022 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3685455768,0⟩,
  ⟨2819,2884,21,.off,3719984173,0⟩,
  ⟨2884,3009,21,.off,3724295751,0⟩,
  ⟨3009,3076,21,.off,3777247847,0⟩,
  ⟨3076,3203,21,.off,3838059851,0⟩,
  ⟨3203,3328,21,.off,3859837108,0⟩,
  ⟨3328,3396,21,.off,3884105387,0⟩,
  ⟨3396,3530,21,.off,3953478258,0⟩,
  ⟨3530,3531,21,.off,3978250230,0⟩,
  ⟨3531,3532,21,.off,4060198411,0⟩,
  ⟨3532,3534,20,.off,4058409298,0⟩,
  ⟨3534,3535,20,.off,4111356845,0⟩,
  ⟨3535,3536,20,.off,4128106425,0⟩,
  ⟨3536,3538,20,.off,4177830638,0⟩,
  ⟨3538,3539,20,.off,4200267224,0⟩,
  ⟨3539,3541,20,.off,4212100620,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5648284 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5648284 63368983834 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private def rowsL15 : List IndexedBlock := [
  ⟨3541,3542,20,.off,4275232055,0⟩,
  ⟨3542,3543,20,.off,4294884633,0⟩,
  ⟨3543,3544,20,.off,1262933771,0⟩]
private theorem checkedL15 : indexedCheck Publication.point pick params 6315493 5648284 rowsL15 = true := by decide +kernel
private theorem L15 (atoms : Atoms) : Ideal.Paid params 5648284 6315493 9833050459 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL15).2⟩

private theorem M59_242 (atoms : Atoms) : Ideal.Paid params 59 242 154123202195 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 242)
    (x := 87564045729) (y := 66559156466) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M242_1115 (atoms : Atoms) : Ideal.Paid params 242 1115 121094736960 [] :=
  Ideal.Paid.append (o := params) (a := 242) (b := 517) (c := 1115)
    (x := 62018725220) (y := 59076011740) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (L03 atoms)

private theorem M59_1115 (atoms : Atoms) : Ideal.Paid params 59 1115 275217939155 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 242) (c := 1115)
    (x := 154123202195) (y := 121094736960) (xs := []) (ys := [])
    (by decide) (by decide) (M59_242 atoms) (M242_1115 atoms)

private theorem M1115_5280 (atoms : Atoms) : Ideal.Paid params 1115 5280 104026292506 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 2423) (c := 5280)
    (x := 53819224924) (y := 50207067582) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M5280_25123 (atoms : Atoms) : Ideal.Paid params 5280 25123 96941327473 [] :=
  Ideal.Paid.append (o := params) (a := 5280) (b := 11515) (c := 25123)
    (x := 48930383014) (y := 48010944459) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M1115_25123 (atoms : Atoms) : Ideal.Paid params 1115 25123 200967619979 [] :=
  Ideal.Paid.append (o := params) (a := 1115) (b := 5280) (c := 25123)
    (x := 104026292506) (y := 96941327473) (xs := []) (ys := [])
    (by decide) (by decide) (M1115_5280 atoms) (M5280_25123 atoms)

private theorem M59_25123 (atoms : Atoms) : Ideal.Paid params 59 25123 476185559134 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 1115) (c := 25123)
    (x := 275217939155) (y := 200967619979) (xs := []) (ys := [])
    (by decide) (by decide) (M59_1115 atoms) (M1115_25123 atoms)

private theorem M25123_119674 (atoms : Atoms) : Ideal.Paid params 25123 119674 95159717056 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 54829) (c := 119674)
    (x := 47522665692) (y := 47637051364) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M119674_570199 (atoms : Atoms) : Ideal.Paid params 119674 570199 98942638701 [] :=
  Ideal.Paid.append (o := params) (a := 119674) (b := 261220) (c := 570199)
    (x := 48757233579) (y := 50185405122) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M25123_570199 (atoms : Atoms) : Ideal.Paid params 25123 570199 194102355757 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 119674) (c := 570199)
    (x := 95159717056) (y := 98942638701) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_119674 atoms) (M119674_570199 atoms)

private theorem M570199_2587549 (atoms : Atoms) : Ideal.Paid params 570199 2587549 105281720299 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 1244660) (c := 2587549)
    (x := 52685312277) (y := 52596408022) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M2587549_6315493 (atoms : Atoms) : Ideal.Paid params 2587549 6315493 73202034293 [] :=
  Ideal.Paid.append (o := params) (a := 2587549) (b := 5648284) (c := 6315493)
    (x := 63368983834) (y := 9833050459) (xs := []) (ys := [])
    (by decide) (by decide) (L14 atoms) (L15 atoms)

private theorem M570199_6315493 (atoms : Atoms) : Ideal.Paid params 570199 6315493 178483754592 [] :=
  Ideal.Paid.append (o := params) (a := 570199) (b := 2587549) (c := 6315493)
    (x := 105281720299) (y := 73202034293) (xs := []) (ys := [])
    (by decide) (by decide) (M570199_2587549 atoms) (M2587549_6315493 atoms)

private theorem M25123_6315493 (atoms : Atoms) : Ideal.Paid params 25123 6315493 372586110349 [] :=
  Ideal.Paid.append (o := params) (a := 25123) (b := 570199) (c := 6315493)
    (x := 194102355757) (y := 178483754592) (xs := []) (ys := [])
    (by decide) (by decide) (M25123_570199 atoms) (M570199_6315493 atoms)

private theorem M59_6315493 (atoms : Atoms) : Ideal.Paid params 59 6315493 848771669483 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 25123) (c := 6315493)
    (x := 476185559134) (y := 372586110349) (xs := []) (ys := [])
    (by decide) (by decide) (M59_25123 atoms) (M25123_6315493 atoms)

private theorem budget : ticks 150652856608 ≤ params.sharpMainLo - ticks 848771669483 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 150652856608 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 848771669483) (amount := 150652856608)
    valid logRange (M59_6315493 atoms) budget

end Ideal.G681
