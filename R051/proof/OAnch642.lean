import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G642 and Blocks.VerifiedGroups.V642. -/
namespace Ideal.G642

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1730480776891955200,1792778084860065587,59,4963147⟩
def heads : Array DesignQuote := #[
  ⟨1,4,415677664641709785,138699863506633241,7856166571724141781469306⟩,
  ⟨1,5,805319475421179033,219699127627961052,7297762575204533664649184⟩,
  ⟨2,5,1036519921829234884,248458416911488679,7162975403630835153692602⟩,
  ⟨2,6,1888849045988559098,390366397339781252,6740562035573976427391174⟩,
  ⟨2,7,3046249099016272954,572751257226456458,6401187192861628390875496⟩,
  ⟨2,8,4559690869162546626,798994860637866978,6149774108221726460536029⟩,
  ⟨2,9,6480651307469260086,1071573104385893032,5969114911071867800036594⟩,
  ⟨2,10,8775675177681918901,1388142056751885777,5812878074114618287637897⟩,
  ⟨2,11,11512744669551724149,1751800641865777194,5692308365095984063802547⟩,
  ⟨2,12,14681393586306979767,2161692938348502244,5591016368313518539723407⟩,
  ⟨2,13,18266409191610309301,2617077619421019945,5500737006807241611681756⟩,
  ⟨2,14,22303417482191751152,3119212571794517067,5423689943569315679151309⟩,
  ⟨3,13,30561909321351530291,3814912120028985698,5316884009725181824435114⟩,
  ⟨3,14,37662852114546624011,4599571646428966957,5221283596153119152952464⟩,
  ⟨3,15,45648269807201274134,5463681223200930642,5140336445017116527530190⟩,
  ⟨4,15,81878550618380517295,8521482320397610191,5068122549932683196681200⟩,
  ⟨5,15,145467770523854752825,13302686505000015216,5032922798249840430349367⟩,
  ⟨6,15,256728880110728918480,20763005637392296707,5016754316706806011155660⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8683569521,159196480⟩,
  ⟨35,66,17,.progression 14,8397648785,149581642⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7637161080,125448664⟩,
  ⟨70,72,17,.progression 14,7201189144,112616943⟩,
  ⟨72,75,17,.progression 14,7003517809,107076299⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6467423970,92535216⟩,
  ⟨79,80,17,.progression 13,6154573179,84591490⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 11,5735747538,74265580⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 10,5260861274,63280539⟩,
  ⟨84,85,17,.progression 10,10007399558,115352259⟩,
  ⟨85,86,17,.progression 9,9450998574,103830652⟩,
  ⟨86,87,16,.progression 9,4515894770,47721722⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87751482688 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7908725015,74716889⟩,
  ⟨90,91,16,.progression 8,3722541126,33440311⟩,
  ⟨91,92,16,.progression 7,3668110690,32546573⟩,
  ⟨92,93,16,.progression 7,6799500771,56581121⟩,
  ⟨93,94,16,.progression 7,3248143212,26025713⟩,
  ⟨94,95,16,.progression 7,3128983177,24321258⟩,
  ⟨95,96,16,.progression 6,6001318242,45096795⟩,
  ⟨96,97,16,.progression 6,5667294161,40589599⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 5,10467677300,70293778⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2418684376,15195420⟩,
  ⟨129,130,16,.progression 5,6768923661,40186605⟩,
  ⟨130,131,16,.progression 5,6447712271,36824908⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66743432972 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 5,2035633909,11146401⟩,
  ⟨132,133,16,.progression 4,3932004417,20917898⟩,
  ⟨133,134,16,.progression 4,5633313416,28863576⟩,
  ⟨134,135,16,.progression 4,3627403583,18071711⟩,
  ⟨135,136,16,.progression 4,1745915768,8439103⟩,
  ⟨136,137,16,.progression 4,6565056417,30272631⟩,
  ⟨137,138,16,.progression 3,1548081637,6820839⟩,
  ⟨138,139,16,.progression 3,4466682643,19062289⟩,
  ⟨139,140,16,.progression 3,4278779043,17641360⟩,
  ⟨140,141,16,.progression 3,4070736840,16141655⟩,
  ⟨141,142,15,.progression 3,3894220088,14934878⟩,
  ⟨142,143,15,.progression 2,3702623248,13655790⟩,
  ⟨143,144,15,.progression 2,4710861012,16717543⟩,
  ⟨144,145,15,.progression 2,5597950358,19073348⟩,
  ⟨145,146,15,.progression 1,3178773356,10369222⟩,
  ⟨146,147,15,.progression 1,3066750690,9721845⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62316636514 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2925303112,8937523⟩,
  ⟨148,149,15,.progression 1,2783370542,8189058⟩,
  ⟨149,150,15,.progression 1,4451395706,12703938⟩,
  ⟨150,151,15,.progression 1,5083153604,14003313⟩,
  ⟨151,152,15,.progression 0,4017714597,10635001⟩,
  ⟨152,153,15,.progression 0,3855056080,9871461⟩,
  ⟨153,154,15,.progression 0,2936268719,7235397⟩,
  ⟨154,155,15,.progression 0,4190753161,9943878⟩,
  ⟨155,156,15,.progression 0,2684387079,6184335⟩,
  ⟨156,157,15,.progression 0,4448792795,9860307⟩,
  ⟨157,158,15,.progression 0,3041361454,6542168⟩,
  ⟨158,159,15,.progression 0,3502254301,7332476⟩,
  ⟨159,160,15,.progression 21,3332302926,6703723⟩,
  ⟨160,161,15,.progression 21,3705784818,7178029⟩,
  ⟨161,162,15,.progression 21,4539724802,8472826⟩,
  ⟨162,163,15,.progression 21,3841823501,6913308⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59480153938 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2757902331,4809273⟩,
  ⟨192,193,15,.progression 21,3502216090,5905434⟩,
  ⟨193,194,14,.progression 21,3347552077,5480030⟩,
  ⟨194,195,14,.progression 21,3622695756,5792213⟩,
  ⟨195,196,14,.progression 21,2286173898,3542906⟩,
  ⟨196,197,14,.progression 21,5071390724,7651835⟩,
  ⟨197,198,14,.progression 21,3106530101,4578105⟩,
  ⟨198,199,14,.progression 21,4287044185,6190518⟩,
  ⟨199,200,14,.progression 21,3131735260,4429549⟩,
  ⟨200,201,14,.progression 20,2998886185,4127292⟩,
  ⟨201,202,14,.progression 20,3143415510,4197364⟩,
  ⟨202,256,14,.progression 20,3003041313,3902893⟩,
  ⟨256,257,14,.progression 20,3908789434,4950131⟩,
  ⟨257,258,14,.progression 20,2746038174,3400892⟩,
  ⟨258,260,14,.progression 20,3558948279,4301810⟩,
  ⟨260,261,14,.progression 20,3848030931,4557346⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54398207839 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2810278090,3269354⟩,
  ⟨262,264,14,.progression 20,2885053846,3302028⟩,
  ⟨264,265,14,.progression 20,4533189258,5121157⟩,
  ⟨265,266,14,.progression 20,2816023435,3144044⟩,
  ⟨266,267,14,.progression 20,3226855041,3571441⟩,
  ⟨267,269,14,.progression 20,2565310915,2821151⟩,
  ⟨269,270,14,.progression 20,3441904251,3771756⟩,
  ⟨270,271,14,.progression 19,3434880673,3697153⟩,
  ⟨271,273,14,.progression 19,3291335741,3486186⟩,
  ⟨273,274,14,.progression 19,3423334262,3569648⟩,
  ⟨274,275,14,.progression 19,3134773877,3227766⟩,
  ⟨275,277,14,.progression 19,3130894194,3191895⟩,
  ⟨277,278,14,.progression 19,3114241858,3149466⟩,
  ⟨278,279,14,.progression 19,3098106040,3116421⟩,
  ⟨279,281,14,.progression 19,3411163770,3420844⟩,
  ⟨281,282,14,.progression 19,2833642926,2840423⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 51205688910 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,13,.progression 19,3331396728,3347499⟩,
  ⟨283,284,13,.progression 19,3089714162,3120079⟩,
  ⟨284,286,13,.progression 19,3152288169,3205743⟩,
  ⟨286,287,13,.progression 19,3465957546,3560549⟩,
  ⟨287,288,13,.progression 19,2962614606,3081650⟩,
  ⟨288,290,12,.progression 19,3338204583,3521774⟩,
  ⟨290,291,12,.progression 19,2636466165,2828536⟩,
  ⟨291,320,11,.progression 19,3513682113,3844679⟩,
  ⟨320,322,11,.progression 19,2916753884,3264889⟩,
  ⟨322,323,11,.progression 19,2932944042,3359525⟩,
  ⟨323,325,11,.progression 19,3471122681,4080129⟩,
  ⟨325,326,10,.progression 19,3372344117,4083117⟩,
  ⟨326,327,10,.progression 19,3163598432,3945025⟩,
  ⟨327,328,10,.progression 19,2968171471,3816660⟩,
  ⟨328,330,10,.progression 19,3007416310,3992373⟩,
  ⟨330,331,10,.progression 19,3033776336,4167548⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50413671120 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,9,.progression 19,2949370187,4199404⟩,
  ⟨332,334,9,.progression 19,3356445882,4954738⟩,
  ⟨334,335,9,.progression 19,3116867282,4776467⟩,
  ⟨335,336,9,.progression 19,3024670041,4817587⟩,
  ⟨336,340,8,.progression 19,2933638314,4862493⟩,
  ⟨340,341,8,.progression 19,3335007368,5753873⟩,
  ⟨341,345,8,.progression 19,3188130151,5733401⟩,
  ⟨345,349,8,.progression 19,2860149429,5368414⟩,
  ⟨349,352,8,.progression 19,3093165264,6052946⟩,
  ⟨352,384,8,.progression 19,3131130711,6391250⟩,
  ⟨384,389,7,.progression 19,2858864021,6107305⟩,
  ⟨389,394,7,.progression 19,3142551662,7006623⟩,
  ⟨394,398,7,.progression 19,3178298414,7423119⟩,
  ⟨398,402,7,.progression 19,3181608868,7773599⟩,
  ⟨402,407,7,.progression 19,3122480322,7988719⟩,
  ⟨407,411,7,.progression 19,2887373913,7719774⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49456681541 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3084194683,8637104⟩,
  ⟨418,452,7,.progression 19,2931342249,8582385⟩,
  ⟨452,458,6,.progression 18,3237189290,9918073⟩,
  ⟨458,463,6,.progression 18,2920482844,9359183⟩,
  ⟨463,470,6,.progression 18,2982039080,9991871⟩,
  ⟨470,475,6,.progression 18,3349243261,11748246⟩,
  ⟨475,482,6,.progression 18,3013875120,11061701⟩,
  ⟨482,516,6,.geometry,3065492113,11190681⟩,
  ⟨516,522,5,.geometry,2988179955,10346633⟩,
  ⟨522,528,5,.geometry,3008710693,9887312⟩,
  ⟨528,533,5,.geometry,3306492794,10296903⟩,
  ⟨533,540,5,.geometry,2902893360,8572005⟩,
  ⟨540,546,5,.geometry,2968627198,8315396⟩,
  ⟨546,581,5,.geometry,3106467990,8247225⟩,
  ⟨581,589,5,.geometry,3107365161,7817956⟩,
  ⟨589,596,5,.geometry,3038522082,7241296⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 49162331843 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3155021526,7121114⟩,
  ⟨604,611,5,.geometry,3106692230,6646270⟩,
  ⟨611,647,5,.geometry,2986003587,6042782⟩,
  ⟨647,654,4,.geometry,3042079914,5837374⟩,
  ⟨654,662,4,.geometry,2994953197,5451969⟩,
  ⟨662,674,4,.geometry,3181775091,5488285⟩,
  ⟨674,716,4,.geometry,3063872410,5006421⟩,
  ⟨716,728,4,.geometry,3140954012,4860581⟩,
  ⟨728,769,4,.geometry,3087098965,4526420⟩,
  ⟨769,782,4,.geometry,3047505429,4228918⟩,
  ⟨782,795,4,.geometry,3182899526,4181281⟩,
  ⟨795,837,4,.geometry,3089869341,3842878⟩,
  ⟨837,852,4,.geometry,3108657683,3657609⟩,
  ⟨852,866,3,.geometry,3117997113,3471455⟩,
  ⟨866,910,3,.geometry,3104522975,3275800⟩,
  ⟨910,924,3,.geometry,3093724990,3093268⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49580360414 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3196269813,3028225⟩,
  ⟨968,981,3,.geometry,3136853268,2813871⟩,
  ⟨981,1024,3,.geometry,3184757435,2704340⟩,
  ⟨1024,1037,3,.geometry,3085409412,2481424⟩,
  ⟨1037,1051,3,.geometry,3246155094,2469394⟩,
  ⟨1051,1097,3,.geometry,3117654594,2244050⟩,
  ⟨1097,1155,3,.geometry,3104845428,2114125⟩,
  ⟨1155,1182,2,.geometry,3211297094,2071373⟩,
  ⟨1182,1238,2,.geometry,3181953272,1945718⟩,
  ⟨1238,1291,2,.geometry,3205081592,1858214⟩,
  ⟨1291,1345,2,.geometry,3151816880,1731166⟩,
  ⟨1345,1372,2,.geometry,3251169210,1691461⟩,
  ⟨1372,1377,2,.geometry,3182086655,1566915⟩,
  ⟨1377,1410,1,.geometry,3166007802,1477307⟩,
  ⟨1410,1415,1,.geometry,3244734451,1433371⟩,
  ⟨1415,1420,1,.geometry,3166556628,1325432⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 50865605014 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3255110132,1289940⟩,
  ⟨1425,1429,1,.geometry,3184641045,1194876⟩,
  ⟨1429,1433,1,.geometry,3182468289,1129859⟩,
  ⟨1433,1439,1,.geometry,3292776009,1105904⟩,
  ⟨1439,1443,1,.geometry,3309252696,1051258⟩,
  ⟨1443,1476,1,.geometry,3273776629,982878⟩,
  ⟨1476,1480,1,.geometry,3271372139,928336⟩,
  ⟨1480,1485,1,.geometry,3243455710,869379⟩,
  ⟨1485,1490,0,.geometry,3274707068,830380⟩,
  ⟨1490,1495,0,.geometry,3337116034,801300⟩,
  ⟨1495,1499,0,.geometry,3337761938,759122⟩,
  ⟨1499,1539,0,.geometry,3274450141,705027⟩,
  ⟨1539,1544,0,.geometry,3344868075,682029⟩,
  ⟨1544,1549,0,.geometry,3351669891,646668⟩,
  ⟨1549,1554,0,.geometry,3355376355,612530⟩,
  ⟨1554,1600,0,.geometry,3335011418,575609⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 52637978664 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3394645984,554059⟩,
  ⟨1605,1610,0,.geometry,3371231278,520166⟩,
  ⟨1610,1615,0,.geometry,3380182078,492602⟩,
  ⟨1615,1666,0,.geometry,3421297602,470953⟩,
  ⟨1666,1671,0,.geometry,3448269648,448159⟩,
  ⟨1671,1676,0,.geometry,3431638647,420879⟩,
  ⟨1676,1729,0,.geometry,3494395097,404385⟩,
  ⟨1729,1734,21,.geometry,3482486892,381160⟩,
  ⟨1734,1739,21,.geometry,3499903884,362689⟩,
  ⟨1739,1795,21,.geometry,3495850741,342961⟩,
  ⟨1795,1800,21,.geometry,3498125023,324762⟩,
  ⟨1800,1856,21,.geometry,3513775428,308573⟩,
  ⟨1856,1861,21,.geometry,3500497381,290826⟩,
  ⟨1861,1920,21,.geometry,3566500453,280179⟩,
  ⟨1920,1925,21,.geometry,3593624705,266780⟩,
  ⟨1925,1928,21,.geometry,1782016890,126714⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1214812 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1214812 53880437578 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1928,1985,21,.off,1756978843,0⟩,
  ⟨1985,1991,21,.off,3602394799,0⟩,
  ⟨1991,2051,21,.off,3594459755,0⟩,
  ⟨2051,2058,21,.off,3643875011,0⟩,
  ⟨2058,2122,21,.off,3680089681,0⟩,
  ⟨2122,2180,21,.off,3635198517,0⟩,
  ⟨2180,2184,21,.off,3708909124,0⟩,
  ⟨2184,2244,21,.off,3724069970,0⟩,
  ⟨2244,2306,21,.off,3746888920,0⟩,
  ⟨2306,2369,21,.off,3819053284,0⟩,
  ⟨2369,2433,21,.off,3818009800,0⟩,
  ⟨2433,2497,21,.off,3851455667,0⟩,
  ⟨2497,2561,21,.off,3887019990,0⟩,
  ⟨2561,2625,21,.off,3916356523,0⟩,
  ⟨2625,2689,21,.off,3979283075,0⟩,
  ⟨2689,2754,21,.off,4026853944,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1214812 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1214812 2587549 58390896903 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,4073957227,0⟩,
  ⟨2819,2884,21,.off,4128115194,0⟩,
  ⟨2884,3009,20,.off,4138858636,0⟩,
  ⟨3009,3076,20,.off,4184553257,0⟩,
  ⟨3076,3203,20,.off,4238238003,0⟩,
  ⟨3203,3328,20,.off,4248129842,0⟩,
  ⟨3328,3396,20,.off,4260233113,0⟩,
  ⟨3396,3530,20,.off,4321230125,0⟩,
  ⟨3530,3531,20,.off,4332788473,0⟩,
  ⟨3531,3532,20,.off,4405853571,0⟩,
  ⟨3532,3534,20,.off,4413377784,0⟩,
  ⟨3534,3535,20,.off,4486329940,0⟩,
  ⟨3535,3536,20,.off,4520600699,0⟩,
  ⟨3536,3537,20,.off,1612022559,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4963147 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 4963147 57364288423 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 129060069486 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66743432972) (y := 62316636514) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216811552174 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87751482688) (y := 129060069486) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113878361777 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59480153938) (y := 54398207839) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 101619360030 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 51205688910) (y := 50413671120) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 215497721807 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113878361777) (y := 101619360030) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 432309273981 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216811552174) (y := 215497721807) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 98619013384 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49456681541) (y := 49162331843) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 100445965428 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49580360414) (y := 50865605014) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 199064978812 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 98619013384) (y := 100445965428) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1214812 (atoms : Atoms) : Ideal.Paid params 261220 1214812 106518416242 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1214812)
    (x := 52637978664) (y := 53880437578) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1214812_4963147 (atoms : Atoms) : Ideal.Paid params 1214812 4963147 115755185326 [] :=
  Ideal.Paid.append (o := params) (a := 1214812) (b := 2587549) (c := 4963147)
    (x := 58390896903) (y := 57364288423) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_4963147 (atoms : Atoms) : Ideal.Paid params 261220 4963147 222273601568 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1214812) (c := 4963147)
    (x := 106518416242) (y := 115755185326) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1214812 atoms) (M1214812_4963147 atoms)

private theorem M11515_4963147 (atoms : Atoms) : Ideal.Paid params 11515 4963147 421338580380 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 4963147)
    (x := 199064978812) (y := 222273601568) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_4963147 atoms)

private theorem M59_4963147 (atoms : Atoms) : Ideal.Paid params 59 4963147 853647854361 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 4963147)
    (x := 432309273981) (y := 421338580380) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_4963147 atoms)

private theorem budget : ticks 145504788745 ≤ params.sharpMainLo - ticks 853647854361 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 145504788745 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 853647854361) (amount := 145504788745)
    valid logRange (M59_4963147 atoms) budget

end Ideal.G642
