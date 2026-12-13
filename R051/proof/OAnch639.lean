import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G639 and Blocks.VerifiedGroups.V639. -/
namespace Ideal.G639

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1556279200000000000,1612305251200000000,59,4963147⟩
def heads : Array DesignQuote := #[
  ⟨1,4,438325083360596747,146256665221446697,7856166572435886884755349⟩,
  ⟨1,5,849195798014140007,231669022207724623,7297762575865689042456562⟩,
  ⟨2,5,1092992767108629023,261995207384874988,7162975404279779218453407⟩,
  ⟨2,6,1991759446065964022,411634777756620894,6740562036184651109300661⟩,
  ⟨2,7,3212218271909208022,603956534386397259,6401187193441556731007001⟩,
  ⟨2,8,4808117080872829912,842526595856240966,6149774108778877530066050⟩,
  ⟨2,9,6833737449318539101,1129955753568413883,5969114911612651688733435⟩,
  ⟨2,10,9253801395428699671,1463772371084283471,5812878074641247588006957⟩,
  ⟨2,11,12139994991246759937,1847244211598126047,5692308365611690110544642⟩,
  ⟨2,12,15481281809133376465,2279468720461156338,5591016368820047835685870⟩,
  ⟨2,13,19261620275581979437,2759664181096294190,5500737007305591868555211⟩,
  ⟨2,14,23518577403146168109,3289157013811053109,5423689944060685703428942⟩,
  ⟨3,13,32227017680841234872,4022760446059378417,5316884010206875551790905⟩,
  ⟨3,14,39714842040854979971,4850170673900104186,5221283596626151769878527⟩,
  ⟨3,15,48135330259936859585,5761359638974600813,5140336445482815575606865⟩,
  ⟨4,15,86339550002445328210,8985759289267543836,5068122550391839882685187⟩,
  ⟨5,15,153393309330864966231,14027458409247796577,5032922798705808124538018⟩,
  ⟨6,15,270716271843811459718,21894239026081419774,5016754317161308889462321⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8685421573,159685852⟩,
  ⟨35,66,17,.progression 14,8399504937,150073085⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7639028369,125945831⟩,
  ⟨70,72,17,.progression 14,7203063215,113117624⟩,
  ⟨72,75,17,.progression 13,7005395252,107501083⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6469310739,92958025⟩,
  ⟨79,80,17,.progression 12,6156465778,84947110⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 11,5737648474,74538823⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 10,5262772298,63509861⟩,
  ⟨84,85,17,.progression 10,10011233371,115813819⟩,
  ⟨85,86,16,.progression 9,9454314006,104210194⟩,
  ⟨86,87,16,.progression 9,4517026947,47912577⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87781398843 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7911009197,75027166⟩,
  ⟨90,91,16,.progression 7,3723687671,33579567⟩,
  ⟨91,92,16,.progression 7,3669258388,32668765⟩,
  ⟨92,93,16,.progression 7,6801807364,56827826⟩,
  ⟨93,94,16,.progression 7,3249299900,26149765⟩,
  ⟨94,95,16,.progression 7,3130142662,24445884⟩,
  ⟨95,96,16,.progression 6,6003643481,45287000⟩,
  ⟨96,97,16,.progression 6,5669627849,40781154⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 5,10472368484,70576319⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2419863046,15266752⟩,
  ⟨129,130,16,.progression 5,6772475095,40402442⟩,
  ⟨130,131,16,.progression 5,6451274522,37042033⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66772512332 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 4,2036825352,11197558⟩,
  ⟨132,133,16,.progression 4,3934392519,21020370⟩,
  ⟨133,134,16,.progression 4,5636905821,29018158⟩,
  ⟨134,135,16,.progression 4,3629803698,18175207⟩,
  ⟨135,136,16,.progression 4,1747118661,8491093⟩,
  ⟨136,137,16,.progression 4,6569886363,30482164⟩,
  ⟨137,138,16,.progression 3,1549293460,6855773⟩,
  ⟨138,139,16,.progression 3,4470326837,19167601⟩,
  ⟨139,140,16,.progression 3,4282432852,17747232⟩,
  ⟨140,141,15,.progression 3,4073330854,16248177⟩,
  ⟨141,142,15,.progression 3,3896389325,15041975⟩,
  ⟨142,143,15,.progression 2,3704799655,13721663⟩,
  ⟨143,144,15,.progression 2,4713771777,16805888⟩,
  ⟨144,145,15,.progression 2,5601600809,19184476⟩,
  ⟨145,146,15,.progression 1,3180971446,10426764⟩,
  ⟨146,147,15,.progression 1,3068953915,9779650⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62360167093 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2927513062,8995673⟩,
  ⟨148,149,15,.progression 1,2785587582,8247572⟩,
  ⟨149,150,15,.progression 1,4455100590,12801964⟩,
  ⟨150,151,15,.progression 1,5087613610,14121672⟩,
  ⟨151,152,15,.progression 0,4021443847,10695150⟩,
  ⟨152,153,15,.progression 0,3858795179,9931930⟩,
  ⟨153,154,15,.progression 0,2939269358,7284075⟩,
  ⟨154,155,15,.progression 0,4195268346,10017357⟩,
  ⟨155,156,15,.progression 0,2687404835,6233569⟩,
  ⟨156,157,15,.progression 0,4454092057,9947057⟩,
  ⟨157,158,15,.progression 0,3045157134,6604472⟩,
  ⟨158,159,15,.progression 21,3506820962,7377702⟩,
  ⟨159,160,15,.progression 21,3336883884,6745937⟩,
  ⟨160,161,15,.progression 21,3711145367,7227587⟩,
  ⟨161,162,15,.progression 21,4546637830,8536944⟩,
  ⟨162,163,15,.progression 21,3847987324,6970664⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59548460292 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2762537857,4852532⟩,
  ⟨192,193,14,.progression 21,3507862440,5963474⟩,
  ⟨193,194,14,.progression 21,3351239623,5538404⟩,
  ⟨194,195,14,.progression 21,3626854910,5858203⟩,
  ⟨195,196,14,.progression 21,2288956740,3587201⟩,
  ⟨196,197,14,.progression 21,5077905701,7755838⟩,
  ⟨197,198,14,.progression 21,3110731619,4645363⟩,
  ⟨198,199,14,.progression 21,4293131260,6288213⟩,
  ⟨199,200,14,.progression 20,3136433493,4477582⟩,
  ⟨200,201,14,.progression 20,3003597769,4170301⟩,
  ⟨201,202,14,.progression 20,3148614607,4244969⟩,
  ⟨202,256,14,.progression 20,3008255928,3950776⟩,
  ⟨256,257,14,.progression 20,3915921864,5015813⟩,
  ⟨257,258,14,.progression 20,2751283245,3449322⟩,
  ⟨258,260,14,.progression 20,3566124314,4368276⟩,
  ⟨260,261,14,.progression 20,3856188652,4633121⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54484439410 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2816534987,3327635⟩,
  ⟨262,264,14,.progression 20,2891812958,3365167⟩,
  ⟨264,265,14,.progression 20,4544325584,5225462⟩,
  ⟨265,266,14,.progression 20,2823309150,3212481⟩,
  ⟨266,267,14,.progression 20,3235624020,3654035⟩,
  ⟨267,269,14,.progression 20,2572640678,2890379⟩,
  ⟨269,270,14,.progression 19,3452194168,3843437⟩,
  ⟨270,271,14,.progression 19,3445694464,3762443⟩,
  ⟨271,273,14,.progression 19,3302179412,3551834⟩,
  ⟨273,274,14,.progression 19,3435200247,3641701⟩,
  ⟨274,275,14,.progression 19,3146178964,3297219⟩,
  ⟨275,277,14,.progression 19,3142828939,3264772⟩,
  ⟨277,278,14,.progression 19,3126711112,3225826⟩,
  ⟨278,279,14,.progression 19,3111111473,3196284⟩,
  ⟨279,281,14,.progression 19,3426215739,3513542⟩,
  ⟨281,282,13,.progression 19,2845424991,2921193⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 51373880296 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,13,.progression 19,3344856800,3447478⟩,
  ⟨283,284,13,.progression 19,3102790456,3217459⟩,
  ⟨284,286,13,.progression 19,3166246490,3309951⟩,
  ⟨286,287,13,.progression 19,3482079084,3681235⟩,
  ⟨287,288,12,.progression 19,2976273928,3190244⟩,
  ⟨288,290,12,.progression 19,3352213820,3650210⟩,
  ⟨290,291,11,.progression 19,2646492810,2935057⟩,
  ⟨291,320,11,.progression 19,3526257082,3993961⟩,
  ⟨320,322,11,.progression 19,2927722662,3395414⟩,
  ⟨322,323,11,.progression 19,2944494666,3497278⟩,
  ⟨323,325,10,.progression 19,3483896062,4251590⟩,
  ⟨325,326,10,.progression 19,3384520655,4258854⟩,
  ⟨326,327,10,.progression 19,3175581088,4118343⟩,
  ⟨327,328,10,.progression 19,2979958602,3987520⟩,
  ⟨328,330,10,.progression 19,3019933641,4174205⟩,
  ⟨330,331,9,.progression 19,3045751778,4360488⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50618538911 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,9,.progression 19,2960414478,4396755⟩,
  ⟨332,334,9,.progression 19,3369623775,5190699⟩,
  ⟨334,335,9,.progression 19,3129701450,5006747⟩,
  ⟨335,336,8,.progression 19,3037482238,5052491⟩,
  ⟨336,340,8,.progression 19,2944269417,5102067⟩,
  ⟨340,341,8,.progression 19,3347678895,6039985⟩,
  ⟨341,345,8,.progression 19,3200839841,6020940⟩,
  ⟨345,349,8,.progression 19,2872120601,5639784⟩,
  ⟨349,352,8,.progression 19,3106730818,6361043⟩,
  ⟨352,384,7,.progression 19,3145073325,6718626⟩,
  ⟨384,389,7,.progression 19,2869636466,6422051⟩,
  ⟨389,394,7,.progression 19,3154951163,7369549⟩,
  ⟨394,398,7,.progression 19,3191475293,7809529⟩,
  ⟨398,402,7,.progression 19,3195442717,8180012⟩,
  ⟨402,407,7,.progression 19,3136727776,8408049⟩,
  ⟨407,411,7,.progression 19,2901165412,8126389⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49665178381 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3099647865,9093533⟩,
  ⟨418,452,6,.progression 19,2946257498,9037218⟩,
  ⟨452,458,6,.progression 18,3250703097,10431747⟩,
  ⟨458,463,6,.progression 18,2933273698,9846265⟩,
  ⟨463,470,6,.progression 18,2995729416,10514137⟩,
  ⟨470,475,6,.progression 18,3365375603,12364789⟩,
  ⟨475,482,6,.geometry,3029092255,11587096⟩,
  ⟨482,516,5,.geometry,3080761148,11162432⟩,
  ⟨516,522,5,.geometry,3000278523,10320514⟩,
  ⟨522,528,5,.geometry,3021483924,9862353⟩,
  ⟨528,533,5,.geometry,3321226700,10270910⟩,
  ⟨533,540,5,.geometry,2916457628,8550366⟩,
  ⟨540,546,5,.geometry,2983162226,8294405⟩,
  ⟨546,581,5,.geometry,3122410660,8226406⟩,
  ⟨581,589,5,.geometry,3124075220,7798220⟩,
  ⟨589,596,5,.geometry,3055642806,7223016⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 49400161674 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3173641728,7103137⟩,
  ⟨604,611,5,.geometry,3125874701,6629492⟩,
  ⟨611,647,4,.geometry,3000847031,6027528⟩,
  ⟨647,654,4,.geometry,3056512782,5822638⟩,
  ⟨654,662,4,.geometry,3009839079,5438206⟩,
  ⟨662,674,4,.geometry,3198352811,5474430⟩,
  ⟨674,716,4,.geometry,3080602689,4993783⟩,
  ⟨716,728,4,.geometry,3158925078,4848311⟩,
  ⟨728,769,4,.geometry,3105589933,4514993⟩,
  ⟨769,782,4,.geometry,3066624109,4218243⟩,
  ⟨782,795,4,.geometry,3203798138,4170726⟩,
  ⟨795,837,4,.geometry,3111090372,3833177⟩,
  ⟨837,852,3,.geometry,3128029591,3648376⟩,
  ⟨852,866,3,.geometry,3133527508,3462691⟩,
  ⟨866,910,3,.geometry,3120729657,3267531⟩,
  ⟨910,924,3,.geometry,3110646747,3085460⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49861170676 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3214579368,3020580⟩,
  ⟨968,981,3,.geometry,3155676176,2806767⟩,
  ⟨981,1024,3,.geometry,3204769314,2697514⟩,
  ⟨1024,1037,3,.geometry,3105692461,2475159⟩,
  ⟨1037,1051,3,.geometry,3268492999,2463160⟩,
  ⟨1051,1097,3,.geometry,3140093100,2238385⟩,
  ⟨1097,1155,2,.geometry,3120137589,2108788⟩,
  ⟨1155,1182,2,.geometry,3226786717,2066144⟩,
  ⟨1182,1238,2,.geometry,3198040313,1940806⟩,
  ⟨1238,1291,2,.geometry,3222056342,1853523⟩,
  ⟨1291,1345,2,.geometry,3169308011,1726796⟩,
  ⟨1345,1372,2,.geometry,3270068830,1687191⟩,
  ⟨1372,1377,1,.geometry,3201042698,1562959⟩,
  ⟨1377,1410,1,.geometry,3183300704,1473578⟩,
  ⟨1410,1415,1,.geometry,3263311434,1429752⟩,
  ⟨1415,1420,1,.geometry,3185536747,1322086⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 51161765991 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3275540830,1286683⟩,
  ⟨1425,1429,1,.geometry,3205560078,1191860⟩,
  ⟨1429,1433,1,.geometry,3204345720,1127007⟩,
  ⟨1433,1439,1,.geometry,3316456610,1103113⟩,
  ⟨1439,1443,1,.geometry,3334139673,1048604⟩,
  ⟨1443,1476,1,.geometry,3299523919,980397⟩,
  ⟨1476,1480,1,.geometry,3298259577,925992⟩,
  ⟨1480,1485,0,.geometry,3267808636,867184⟩,
  ⟨1485,1490,0,.geometry,3292508631,828284⟩,
  ⟨1490,1495,0,.geometry,3356128649,799278⟩,
  ⟨1495,1499,0,.geometry,3357678138,757205⟩,
  ⟨1499,1539,0,.geometry,3294911925,703247⟩,
  ⟨1539,1544,0,.geometry,3366740440,680307⟩,
  ⟨1544,1549,0,.geometry,3374608201,645036⟩,
  ⟨1549,1554,0,.geometry,3379398603,610984⟩,
  ⟨1554,1600,0,.geometry,3359989418,574156⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 52997728385 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3421223898,552661⟩,
  ⟨1605,1610,0,.geometry,3398813764,518853⟩,
  ⟨1610,1615,0,.geometry,3409084804,491358⟩,
  ⟨1615,1666,0,.geometry,3451849971,469765⟩,
  ⟨1666,1671,0,.geometry,3480418820,447028⟩,
  ⟨1671,1676,0,.geometry,3465031744,419816⟩,
  ⟨1676,1729,21,.geometry,3519184874,403364⟩,
  ⟨1729,1734,21,.geometry,3503121198,380197⟩,
  ⟨1734,1739,21,.geometry,3521621862,361774⟩,
  ⟨1739,1795,21,.geometry,3518559775,342095⟩,
  ⟨1795,1800,21,.geometry,3521908787,323943⟩,
  ⟨1800,1856,21,.geometry,3538775124,307794⟩,
  ⟨1856,1861,21,.geometry,3526541438,290092⟩,
  ⟨1861,1920,21,.geometry,3594244785,279471⟩,
  ⟨1920,1924,21,.geometry,2803582434,207175⟩,
  ⟨1924,1925,21,.off,818636451,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1185391 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1185391 52498395115 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1925,1985,21,.off,3569962443,0⟩,
  ⟨1985,1991,21,.off,3634362733,0⟩,
  ⟨1991,2051,21,.off,3627767456,0⟩,
  ⟨2051,2058,21,.off,3679116913,0⟩,
  ⟨2058,2122,21,.off,3717226116,0⟩,
  ⟨2122,2180,21,.off,3673452283,0⟩,
  ⟨2180,2184,21,.off,3749595634,0⟩,
  ⟨2184,2244,21,.off,3766638163,0⟩,
  ⟨2244,2306,21,.off,3791496416,0⟩,
  ⟨2306,2369,21,.off,3866382667,0⟩,
  ⟨2369,2433,21,.off,3867247933,0⟩,
  ⟨2433,2497,21,.off,3903109760,0⟩,
  ⟨2497,2561,21,.off,3941207626,0⟩,
  ⟨2561,2625,21,.off,3973076597,0⟩,
  ⟨2625,2689,21,.off,4039134216,0⟩,
  ⟨2689,2754,21,.off,4089718186,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1185391 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1185391 2587549 60889495142 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,4139925822,0⟩,
  ⟨2819,2884,20,.off,4185866050,0⟩,
  ⟨2884,3009,20,.off,4179677229,0⟩,
  ⟨3009,3076,20,.off,4227602020,0⟩,
  ⟨3076,3203,20,.off,4283697664,0⟩,
  ⟨3203,3328,20,.off,4295625664,0⟩,
  ⟨3328,3396,20,.off,4309863621,0⟩,
  ⟨3396,3530,20,.off,4373645726,0⟩,
  ⟨3530,3531,20,.off,4387485887,0⟩,
  ⟨3531,3532,20,.off,4463716664,0⟩,
  ⟨3532,3534,20,.off,4473652389,0⟩,
  ⟨3534,3535,20,.off,4550001382,0⟩,
  ⟨3535,3536,20,.off,4587247285,0⟩,
  ⟨3536,3537,20,.off,1636402592,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4963147 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 4963147 58094409995 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 129132679425 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66772512332) (y := 62360167093) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216914078268 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87781398843) (y := 129132679425) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 114032899702 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59548460292) (y := 54484439410) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 101992419207 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 51373880296) (y := 50618538911) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 216025318909 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 114032899702) (y := 101992419207) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 432939397177 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216914078268) (y := 216025318909) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 99065340055 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49665178381) (y := 49400161674) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 101022936667 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49861170676) (y := 51161765991) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 200088276722 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 99065340055) (y := 101022936667) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1185391 (atoms : Atoms) : Ideal.Paid params 261220 1185391 105496123500 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1185391)
    (x := 52997728385) (y := 52498395115) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1185391_4963147 (atoms : Atoms) : Ideal.Paid params 1185391 4963147 118983905137 [] :=
  Ideal.Paid.append (o := params) (a := 1185391) (b := 2587549) (c := 4963147)
    (x := 60889495142) (y := 58094409995) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_4963147 (atoms : Atoms) : Ideal.Paid params 261220 4963147 224480028637 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1185391) (c := 4963147)
    (x := 105496123500) (y := 118983905137) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1185391 atoms) (M1185391_4963147 atoms)

private theorem M11515_4963147 (atoms : Atoms) : Ideal.Paid params 11515 4963147 424568305359 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 4963147)
    (x := 200088276722) (y := 224480028637) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_4963147 atoms)

private theorem M59_4963147 (atoms : Atoms) : Ideal.Paid params 59 4963147 857507702536 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 4963147)
    (x := 432939397177) (y := 424568305359) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_4963147 atoms)

private theorem budget : ticks 141598774639 ≤ params.sharpMainLo - ticks 857507702536 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 141598774639 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 857507702536) (amount := 141598774639)
    valid logRange (M59_4963147 atoms) budget

end Ideal.G639
