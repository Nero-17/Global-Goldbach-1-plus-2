import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G659 and Blocks.VerifiedGroups.V659. -/
namespace Ideal.G659

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2725955850730784501,2791378791148323329,59,5632742⟩
def heads : Array DesignQuote := #[
  ⟨1,4,331192630849283050,110509601929000001,7856166569069013143604644⟩,
  ⟨1,5,641641104584461712,175046049249741470,7297762572738127405456275⟩,
  ⟨2,5,825850868875430692,197960113691712599,7162975401209982572110117⟩,
  ⟨2,6,1504947076460593733,311025794011786910,6740562033295885817605639⟩,
  ⟨2,7,2427109611764998032,456341569776692422,6401187190698235433644777⟩,
  ⟨2,8,3632949628065510068,636601953023441706,6149774106143302944172803⟩,
  ⟨2,9,5163481565598870575,853779623206654976,5969114909054501213114334⟩,
  ⟨2,10,6992049847200197655,1106007044521841315,5812878072150054667188831⟩,
  ⟨2,11,9172819519779139717,1395753295620909982,5692308363172169081299447⟩,
  ⟨2,12,11697451603790111060,1722336418147943238,5591016366423936955785403⟩,
  ⟨2,13,14553825297675923940,2085165757395864111,5500737004948171513969896⟩,
  ⟨2,14,17770325738331529944,2485243539006505195,5423689941736284981469825⟩,
  ⟨3,13,24350307994443907498,3039544590167232912,5316884007928248056605411⟩,
  ⟨3,14,30008008951481616014,3664724815439138999,5221283594388495213784042⟩,
  ⟨3,15,36370418367800024789,4353207146552172162,5140336443279850091181059⟩,
  ⟨4,15,65237021220756588290,6789520878130601868,5068122548219822706812446⟩,
  ⟨5,15,115901954458205058547,10598962054375248070,5032922796548876311043225⟩,
  ⟨6,15,204549632511515686559,16542997446627421848,5016754315011306312439863⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8676660537,157370902⟩,
  ⟨35,66,17,.progression 14,8390724504,147748336⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7630195252,123594007⟩,
  ⟨70,72,17,.progression 14,7194198018,110749179⟩,
  ⟨72,75,17,.progression 14,6996514107,105202151⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 14,6460385473,90877750⟩,
  ⟨79,80,17,.progression 13,6147512934,83004781⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 13,5728656192,72938725⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 11,5253732294,62283522⟩,
  ⟨84,85,17,.progression 11,9993097714,113513278⟩,
  ⟨85,86,17,.progression 10,9436647249,102098381⟩,
  ⟨86,87,17,.progression 10,4508880590,46922919⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87633508795 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,17,.progression 9,7898394368,73468559⟩,
  ⟨90,91,17,.progression 8,3718140717,32857241⟩,
  ⟨91,92,16,.progression 8,3663829264,31965216⟩,
  ⟨92,93,16,.progression 8,6790896144,55596079⟩,
  ⟨93,94,16,.progression 7,3243828245,25562946⟩,
  ⟨94,95,16,.progression 7,3124657777,23856346⟩,
  ⟨95,96,16,.progression 7,5992644057,44180611⟩,
  ⟨96,97,16,.progression 7,5658588455,39792832⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 6,10450177076,68853167⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 6,2414287410,14906378⟩,
  ⟨129,130,16,.progression 5,6755675220,39381437⟩,
  ⟨130,131,16,.progression 5,6434423477,36014936⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66631977958 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2031189290,10874620⟩,
  ⟨132,133,16,.progression 5,3923095728,20429290⟩,
  ⟨133,134,16,.progression 5,5619912130,28231796⟩,
  ⟨134,135,16,.progression 4,3618450076,17685625⟩,
  ⟨135,136,16,.progression 4,1741428437,8245158⟩,
  ⟨136,137,16,.progression 4,6547038554,29490980⟩,
  ⟨137,138,16,.progression 4,1543560993,6639977⟩,
  ⟨138,139,16,.progression 4,4453088165,18592247⟩,
  ⟨139,140,16,.progression 4,4265148693,17245114⟩,
  ⟨140,141,16,.progression 3,4057064956,15744282⟩,
  ⟨141,142,16,.progression 3,3881375171,14535358⟩,
  ⟨142,143,16,.progression 3,3691142034,13288470⟩,
  ⟨143,144,16,.progression 3,4697163070,16318600⟩,
  ⟨144,145,16,.progression 2,5582901621,18658794⟩,
  ⟨145,146,15,.progression 2,3170573491,10122773⟩,
  ⟨146,147,15,.progression 2,3058531673,9486965⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62137254131 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 2,2917059007,8716620⟩,
  ⟨148,149,15,.progression 1,2775099987,7970774⟩,
  ⟨149,150,15,.progression 1,4437574827,12338254⟩,
  ⟨150,151,15,.progression 1,5066515777,13561783⟩,
  ⟨151,152,15,.progression 1,4003802819,10305375⟩,
  ⟨152,153,15,.progression 1,3841107564,9598058⟩,
  ⟨153,154,15,.progression 0,2925074990,7053803⟩,
  ⟨154,155,15,.progression 0,4173909496,9669766⟩,
  ⟨155,156,15,.progression 0,2673129494,6000671⟩,
  ⟨156,157,15,.progression 0,4429024167,9536693⟩,
  ⟨157,158,15,.progression 0,3027201863,6309745⟩,
  ⟨158,159,15,.progression 0,3485218609,7052136⟩,
  ⟨159,160,15,.progression 0,3315213896,6481314⟩,
  ⟨160,161,15,.progression 0,3685787564,6981069⟩,
  ⟨161,162,15,.progression 21,4513936105,8233638⟩,
  ⟨162,163,15,.progression 21,3818829675,6699344⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59224994883 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2740609739,4647895⟩,
  ⟨192,193,15,.progression 21,3479089107,5688917⟩,
  ⟨193,194,15,.progression 21,3324708226,5262266⟩,
  ⟨194,195,15,.progression 21,3599059825,5546039⟩,
  ⟨195,196,15,.progression 21,2272275716,3377666⟩,
  ⟨196,197,15,.progression 21,5042758735,7263855⟩,
  ⟨197,198,15,.progression 21,3090345118,4327202⟩,
  ⟨198,199,14,.progression 21,4264336665,5826070⟩,
  ⟨199,200,14,.progression 21,3114208739,4147433⟩,
  ⟨200,201,14,.progression 21,2981309865,3893341⟩,
  ⟨201,202,14,.progression 21,3124020546,3999795⟩,
  ⟨202,256,14,.progression 20,2983588456,3724268⟩,
  ⟨256,257,14,.progression 20,3882182272,4705104⟩,
  ⟨257,258,14,.progression 20,2726471708,3220227⟩,
  ⟨258,260,14,.progression 20,3532178447,4053862⟩,
  ⟨260,261,14,.progression 20,3817598968,4274670⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54048700742 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2786937056,3051941⟩,
  ⟨262,264,14,.progression 20,2859839327,3066489⟩,
  ⟨264,265,14,.progression 20,4491645765,4732051⟩,
  ⟨265,266,14,.progression 20,2788844449,2888744⟩,
  ⟨266,267,14,.progression 20,3194142814,3263331⟩,
  ⟨267,269,14,.progression 20,2537967610,2562898⟩,
  ⟨269,270,14,.progression 20,3403518243,3408309⟩,
  ⟨270,271,14,.progression 20,3394540379,3375611⟩,
  ⟨271,273,14,.progression 20,3250883984,3220310⟩,
  ⟨273,274,14,.progression 19,3379068812,3300855⟩,
  ⟨274,275,14,.progression 19,3092227782,2968675⟩,
  ⟨275,277,14,.progression 19,3086372238,2920029⟩,
  ⟨277,278,14,.progression 19,3067725943,2864608⟩,
  ⟨278,279,14,.progression 19,3049589940,2818496⟩,
  ⟨279,281,14,.progression 19,3355013172,3075042⟩,
  ⟨281,282,14,.progression 19,2784844718,2539118⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 50573218739 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,14,.progression 19,3272666159,2974531⟩,
  ⟨283,284,14,.progression 19,3034926073,2756810⟩,
  ⟨284,286,14,.progression 19,3096058812,2816998⟩,
  ⟨286,287,14,.progression 19,3403716602,3110337⟩,
  ⟨287,288,13,.progression 19,2908644410,2676547⟩,
  ⟨288,290,13,.progression 19,3275279504,3042648⟩,
  ⟨290,291,13,.progression 19,2586653805,2431165⟩,
  ⟨291,320,13,.progression 19,3449031952,3287787⟩,
  ⟨320,322,13,.progression 19,2865842086,2777970⟩,
  ⟨322,323,13,.progression 19,2884455083,2845644⟩,
  ⟨323,325,12,.progression 19,3414833889,3440504⟩,
  ⟨325,326,11,.progression 19,3319228465,3427540⟩,
  ⟨326,327,11,.progression 19,3113493624,3298469⟩,
  ⟨327,328,11,.progression 19,2920892051,3179279⟩,
  ⟨328,330,11,.progression 19,2959227010,3314059⟩,
  ⟨330,331,10,.progression 19,2984336875,3447795⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 49538114483 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,10,.progression 19,2900117636,3463198⟩,
  ⟨332,334,10,.progression 19,3300297569,4074498⟩,
  ⟨334,335,10,.progression 19,3064630535,3917418⟩,
  ⟨335,336,10,.progression 19,2973879710,3941291⟩,
  ⟨336,340,9,.progression 19,2884236427,3968774⟩,
  ⟨340,341,9,.progression 19,3278991672,4686548⟩,
  ⟨341,345,9,.progression 19,3134728750,4660751⟩,
  ⟨345,349,9,.progression 19,2812381903,4356083⟩,
  ⟨349,352,9,.progression 19,3041658210,4903608⟩,
  ⟨352,384,8,.progression 19,3077459883,5169992⟩,
  ⟨384,389,8,.progression 19,2807822596,4933161⟩,
  ⟨389,394,8,.progression 19,3086862938,5652746⟩,
  ⟨394,398,8,.progression 19,3122451836,5981635⟩,
  ⟨398,402,8,.progression 19,3126184364,6257498⟩,
  ⟨402,407,8,.progression 19,3068586045,6424427⟩,
  ⟨407,411,7,.progression 19,2835925430,6202919⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 48594810051 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3026547382,6934418⟩,
  ⟨418,452,7,.progression 19,2873995064,6885654⟩,
  ⟨452,458,7,.progression 19,3171225721,7960488⟩,
  ⟨458,463,7,.progression 19,2861792587,7524731⟩,
  ⟨463,470,7,.progression 18,2922973103,8043585⟩,
  ⟨470,475,7,.progression 18,3283937331,9448267⟩,
  ⟨475,482,7,.progression 18,2956064575,8888350⟩,
  ⟨482,516,6,.progression 18,3004951910,9457367⟩,
  ⟨516,522,6,.progression 18,2927125557,9636044⟩,
  ⟨522,528,6,.geometry,2948528037,9991470⟩,
  ⟨528,533,6,.geometry,3241873102,10405376⟩,
  ⟨533,540,6,.geometry,2847532437,8662307⟩,
  ⟨540,546,6,.geometry,2913458856,8402995⟩,
  ⟨546,581,5,.geometry,3046994676,8334106⟩,
  ⟨581,589,5,.geometry,3045029142,7900315⟩,
  ⟨589,596,5,.geometry,2974654097,7317580⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 48182476630 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3085559817,7196131⟩,
  ⟨604,611,5,.geometry,3035133006,6716286⟩,
  ⟨611,647,5,.geometry,2913960309,6106440⟩,
  ⟨647,654,5,.geometry,2969503694,5898868⟩,
  ⟨654,662,5,.geometry,2925679110,5509403⟩,
  ⟨662,674,5,.geometry,3110635490,5546101⟩,
  ⟨674,716,5,.geometry,2997835114,5059161⟩,
  ⟨716,728,4,.geometry,3073913868,4911785⟩,
  ⟨728,769,4,.geometry,3018119359,4574104⟩,
  ⟨769,782,4,.geometry,2976184176,4273468⟩,
  ⟨782,795,4,.geometry,3104938324,4225329⟩,
  ⟨795,837,4,.geometry,3010705372,3883361⟩,
  ⟨837,852,4,.geometry,3025342889,3696140⟩,
  ⟨852,866,4,.geometry,3033286011,3508025⟩,
  ⟨866,910,4,.geometry,3023607346,3310309⟩,
  ⟨910,924,4,.geometry,3016648165,3125854⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 48398592815 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,4,.geometry,3120449825,3060125⟩,
  ⟨968,981,4,.geometry,3066376356,2843513⟩,
  ⟨981,1024,3,.geometry,3110104146,2732829⟩,
  ⟨1024,1037,3,.geometry,3009744539,2507564⟩,
  ⟨1037,1051,3,.geometry,3162824681,2495408⟩,
  ⟨1051,1097,3,.geometry,3033948899,2267690⟩,
  ⟨1097,1155,3,.geometry,3017689505,2136396⟩,
  ⟨1155,1182,3,.geometry,3124902658,2093194⟩,
  ⟨1182,1238,3,.geometry,3101215734,1966215⟩,
  ⟨1238,1291,3,.geometry,3128832136,1877789⟩,
  ⟨1291,1345,3,.geometry,3082089754,1749403⟩,
  ⟨1345,1372,2,.geometry,3180665146,1709279⟩,
  ⟨1372,1377,2,.geometry,3109790283,1583421⟩,
  ⟨1377,1410,2,.geometry,3091028205,1492870⟩,
  ⟨1410,1415,2,.geometry,3167045417,1448471⟩,
  ⟨1415,1420,2,.geometry,3089896411,1339395⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 49629907257 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,2,.geometry,3175393214,1303528⟩,
  ⟨1425,1429,2,.geometry,3105724803,1207463⟩,
  ⟨1429,1433,1,.geometry,3100855651,1141762⟩,
  ⟨1433,1439,1,.geometry,3204436741,1117554⟩,
  ⟨1439,1443,1,.geometry,3216413103,1062333⟩,
  ⟨1443,1476,1,.geometry,3177727683,993232⟩,
  ⟨1476,1480,1,.geometry,3171069931,938115⟩,
  ⟨1480,1485,1,.geometry,3139538160,878537⟩,
  ⟨1485,1490,1,.geometry,3168146952,839128⟩,
  ⟨1490,1495,1,.geometry,3234648296,809742⟩,
  ⟨1495,1499,1,.geometry,3241592345,767119⟩,
  ⟨1499,1539,1,.geometry,3186584677,712454⟩,
  ⟨1539,1544,1,.geometry,3261921259,689214⟩,
  ⟨1544,1549,0,.geometry,3266099700,653480⟩,
  ⟨1549,1554,0,.geometry,3265762593,618983⟩,
  ⟨1554,1600,0,.geometry,3241832270,581673⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 51172061695 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3295498438,559896⟩,
  ⟨1605,1610,0,.geometry,3268336225,525646⟩,
  ⟨1610,1615,0,.geometry,3272361940,497791⟩,
  ⟨1615,1666,0,.geometry,3307323553,475915⟩,
  ⟨1666,1671,0,.geometry,3328338808,452880⟩,
  ⟨1671,1676,0,.geometry,3307067409,425312⟩,
  ⟨1676,1729,0,.geometry,3362077207,408644⟩,
  ⟨1729,1734,0,.geometry,3354688982,385175⟩,
  ⟨1734,1739,0,.geometry,3380741928,366510⟩,
  ⟨1739,1795,0,.geometry,3386435427,346574⟩,
  ⟨1795,1800,0,.geometry,3398656151,328183⟩,
  ⟨1800,1856,21,.geometry,3420515342,311823⟩,
  ⟨1856,1861,21,.geometry,3403341361,293889⟩,
  ⟨1861,1920,21,.geometry,3463001646,283130⟩,
  ⟨1920,1925,21,.geometry,3484599519,269590⟩,
  ⟨1925,1985,21,.geometry,3427691136,250981⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1244660 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1244660 53866857011 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1985,1991,21,.geometry,3483140059,241264⟩,
  ⟨1991,2051,21,.geometry,3470207081,227277⟩,
  ⟨2051,2055,21,.geometry,1856974835,116437⟩,
  ⟨2055,2058,21,.off,1654546668,0⟩,
  ⟨2058,2122,21,.off,3541554114,0⟩,
  ⟨2122,2180,21,.off,3492494803,0⟩,
  ⟨2180,2184,21,.off,3557130185,0⟩,
  ⟨2184,2244,21,.off,3565271506,0⟩,
  ⟨2244,2306,21,.off,3580482944,0⟩,
  ⟨2306,2369,21,.off,3642493444,0⟩,
  ⟨2369,2433,21,.off,3634329466,0⟩,
  ⟨2433,2497,21,.off,3658762721,0⟩,
  ⟨2497,2561,21,.off,3684875792,0⟩,
  ⟨2561,2625,21,.off,3704765196,0⟩,
  ⟨2625,2689,21,.off,3756011460,0⟩,
  ⟨2689,2754,21,.off,3792342109,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1244660 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1244660 2587549 54075967361 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,3827864765,0⟩,
  ⟨2819,2884,21,.off,3869588577,0⟩,
  ⟨2884,3009,21,.off,3880086780,0⟩,
  ⟨3009,3076,21,.off,3941522087,0⟩,
  ⟨3076,3203,21,.off,4011504105,0⟩,
  ⟨3203,3328,21,.off,4041018744,0⟩,
  ⟨3328,3396,21,.off,4073397638,0⟩,
  ⟨3396,3530,20,.off,4125696412,0⟩,
  ⟨3530,3531,20,.off,4128742572,0⟩,
  ⟨3531,3532,20,.off,4189998270,0⟩,
  ⟨3532,3534,20,.off,4188526457,0⟩,
  ⟨3534,3535,20,.off,4248806888,0⟩,
  ⟨3535,3536,20,.off,4271979027,0⟩,
  ⟨3536,3538,20,.off,4329536667,0⟩,
  ⟨3538,3539,20,.off,4359133176,0⟩,
  ⟨3539,3540,20,.off,4131407779,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 5632742 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 5632742 65618809944 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 128769232089 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66631977958) (y := 62137254131) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216402740884 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87633508795) (y := 128769232089) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113273695625 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59224994883) (y := 54048700742) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 100111333222 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 50573218739) (y := 49538114483) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 213385028847 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113273695625) (y := 100111333222) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 429787769731 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216402740884) (y := 213385028847) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 96777286681 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 48594810051) (y := 48182476630) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 98028500072 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 48398592815) (y := 49629907257) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 194805786753 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 96777286681) (y := 98028500072) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1244660 (atoms : Atoms) : Ideal.Paid params 261220 1244660 105038918706 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1244660)
    (x := 51172061695) (y := 53866857011) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1244660_5632742 (atoms : Atoms) : Ideal.Paid params 1244660 5632742 119694777305 [] :=
  Ideal.Paid.append (o := params) (a := 1244660) (b := 2587549) (c := 5632742)
    (x := 54075967361) (y := 65618809944) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_5632742 (atoms : Atoms) : Ideal.Paid params 261220 5632742 224733696011 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1244660) (c := 5632742)
    (x := 105038918706) (y := 119694777305) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1244660 atoms) (M1244660_5632742 atoms)

private theorem M11515_5632742 (atoms : Atoms) : Ideal.Paid params 11515 5632742 419539482764 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 5632742)
    (x := 194805786753) (y := 224733696011) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_5632742 atoms)

private theorem M59_5632742 (atoms : Atoms) : Ideal.Paid params 59 5632742 849327252495 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 5632742)
    (x := 429787769731) (y := 419539482764) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_5632742 atoms)

private theorem budget : ticks 149997611930 ≤ params.sharpMainLo - ticks 849327252495 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 149997611930 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 849327252495) (amount := 149997611930)
    valid logRange (M59_5632742 atoms) budget

end Ideal.G659
