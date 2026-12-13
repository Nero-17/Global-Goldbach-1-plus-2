import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G640 and Blocks.VerifiedGroups.V640. -/
namespace Ideal.G640

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1612305251200000000,1670348240243200000,59,4963147⟩
def heads : Array DesignQuote := #[
  ⟨1,4,430642061585320232,143693058625641827,7856166572194430973894263⟩,
  ⟨1,5,834310978421587331,227608296274474653,7297762575641395438985112⟩,
  ⟨2,5,1073834641176835336,257402919979004061,7162975404059628240903592⟩,
  ⟨2,6,1956847615529240266,404419587736242918,6740562035977482825487403⟩,
  ⟨2,7,3155914072972795302,593370302621929415,6401187193244818987460721⟩,
  ⟨2,8,4723839750316785115,827758675809603941,6149774108589866859870354⟩,
  ⟨2,9,6713954769026672594,1110149736396959369,5969114911429193501495554⟩,
  ⟨2,10,9091599504456092148,1438115171122921712,5812878074462591272958668⟩,
  ⟨2,11,11927203505392011598,1814865465386832665,5692308365436739453802801⟩,
  ⟨2,12,15209923792117902331,2239513884639778625,5591016368648210345031173⟩,
  ⟨2,13,18923999969924210355,2711292414338497987,5500737007136529075364659⟩,
  ⟨2,14,23106340571603102430,3231504225116077437,5423689943893990918689260⟩,
  ⟨3,13,31662138126968045342,3952248957251355721,5316884010043463401629583⟩,
  ⟨3,14,39018714880351284716,4765156226787123133,5221283596465677857434927⟩,
  ⟨3,15,47291607632983114676,5660373748527035529,5140336445324829539143325⟩,
  ⟨4,15,84826178618975041275,8828255685945243973,5068122550236073309321781⟩,
  ⟨5,15,150704610545274565096,13781583222322962182,5032922798551123400448945⟩,
  ⟨6,15,265971120242752626091,21510473845243970922,5016754317007121096720435⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨34,35,17,.progression 14,8684793274,159519835⟩,
  ⟨35,66,17,.progression 14,8398875247,149906366⟩,
  ⟨66,67,18,.geometry,0,0⟩,
  ⟨67,70,17,.progression 14,7638394901,125777169⟩,
  ⟨70,72,17,.progression 14,7202427446,112947771⟩,
  ⟨72,75,17,.progression 13,7004758339,107359020⟩,
  ⟨75,76,18,.geometry,0,0⟩,
  ⟨76,79,17,.progression 13,6468670662,92814589⟩,
  ⟨79,80,17,.progression 12,6155823724,84828681⟩,
  ⟨80,81,18,.geometry,0,0⟩,
  ⟨81,82,17,.progression 11,5737003591,74446127⟩,
  ⟨82,83,18,.geometry,0,0⟩,
  ⟨83,84,17,.progression 10,5262123993,63432064⟩,
  ⟨84,85,17,.progression 10,10009932769,115657237⟩,
  ⟨85,86,17,.progression 9,9453540550,104081437⟩,
  ⟨86,87,16,.progression 9,4516642862,47847831⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 116 59 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 59 116 87771605485 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨87,88,18,.geometry,0,0⟩,
  ⟨88,89,18,.geometry,0,0⟩,
  ⟨89,90,16,.progression 8,7910234300,74921906⟩,
  ⟨90,91,16,.progression 7,3723298712,33538192⟩,
  ⟨91,92,16,.progression 7,3668869037,32627312⟩,
  ⟨92,93,16,.progression 7,6801024864,56744132⟩,
  ⟨93,94,16,.progression 7,3248907500,26107681⟩,
  ⟨94,95,16,.progression 7,3129749312,24403605⟩,
  ⟨95,96,16,.progression 6,6002854655,45222474⟩,
  ⟨96,97,16,.progression 6,5668836157,40716170⟩,
  ⟨97,98,18,.geometry,0,0⟩,
  ⟨98,99,16,.progression 5,10470777024,70480468⟩,
  ⟨99,128,18,.geometry,0,0⟩,
  ⟨128,129,16,.progression 5,2419463188,15242553⟩,
  ⟨129,130,16,.progression 5,6771270289,40329220⟩,
  ⟨130,131,16,.progression 5,6450066047,36968375⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 242 116 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 116 242 66762653173 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨131,132,16,.progression 4,2036421161,11180251⟩,
  ⟨132,133,16,.progression 4,3933582367,20985607⟩,
  ⟨133,134,16,.progression 4,5635687116,28965717⟩,
  ⟨134,135,16,.progression 4,3628989471,18140097⟩,
  ⟨135,136,16,.progression 4,1746710586,8473456⟩,
  ⟨136,137,16,.progression 4,6568247828,30411081⟩,
  ⟨137,138,16,.progression 3,1548882355,6843922⟩,
  ⟨138,139,16,.progression 3,4469090563,19131875⟩,
  ⟨139,140,16,.progression 3,4281193316,17711315⟩,
  ⟨140,141,15,.progression 3,4072597098,16212040⟩,
  ⟨141,142,15,.progression 3,3895653422,15005643⟩,
  ⟨142,143,15,.progression 2,3704061320,13699316⟩,
  ⟨143,144,15,.progression 2,4712784315,16775917⟩,
  ⟨144,145,15,.progression 2,5600362412,19146776⟩,
  ⟨145,146,15,.progression 1,3180225755,10407243⟩,
  ⟨146,147,15,.progression 1,3068206482,9760040⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 517 242 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 242 517 62345545863 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨147,148,15,.progression 1,2926763348,8975946⟩,
  ⟨148,149,15,.progression 1,2784835463,8227721⟩,
  ⟨149,150,15,.progression 1,4453843727,12768709⟩,
  ⟨150,151,15,.progression 1,5086100576,14081519⟩,
  ⟨151,152,15,.progression 0,4020178718,10674745⟩,
  ⟨152,153,15,.progression 0,3857526708,9911416⟩,
  ⟨153,154,15,.progression 0,2938251406,7267561⟩,
  ⟨154,155,15,.progression 0,4193736592,9992430⟩,
  ⟨155,156,15,.progression 0,2686381077,6216867⟩,
  ⟨156,157,15,.progression 0,4452294309,9917627⟩,
  ⟨157,158,15,.progression 0,3043869469,6583335⟩,
  ⟨158,159,15,.progression 21,3505271745,7363474⟩,
  ⟨159,160,15,.progression 21,3335329818,6731616⟩,
  ⟨160,161,15,.progression 21,3709326828,7210775⟩,
  ⟨161,162,15,.progression 21,4544292620,8515192⟩,
  ⟨162,163,15,.progression 21,3845896278,6951207⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 1115 517 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 517 1115 59525288822 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨163,192,15,.progression 21,2760965279,4837857⟩,
  ⟨192,193,15,.progression 21,3506312453,5943785⟩,
  ⟨193,194,14,.progression 21,3349988642,5518601⟩,
  ⟨194,195,14,.progression 21,3625443939,5835816⟩,
  ⟨195,196,14,.progression 21,2288012675,3572174⟩,
  ⟨196,197,14,.progression 21,5075695528,7720556⟩,
  ⟨197,198,14,.progression 21,3109306275,4622546⟩,
  ⟨198,199,14,.progression 21,4291066251,6255071⟩,
  ⟨199,200,14,.progression 20,3134839642,4463073⟩,
  ⟨200,201,14,.progression 20,3001999388,4155711⟩,
  ⟨201,202,14,.progression 20,3146850840,4228819⟩,
  ⟨202,256,14,.progression 20,3006486896,3934532⟩,
  ⟨256,257,14,.progression 20,3913502223,4993531⟩,
  ⟨257,258,14,.progression 20,2749503881,3432893⟩,
  ⟨258,260,14,.progression 20,3563689880,4345728⟩,
  ⟨260,261,14,.progression 20,3853421186,4607415⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 2423 1115 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 1115 2423 54455553086 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨261,262,14,.progression 20,2814412366,3307863⟩,
  ⟨262,264,14,.progression 20,2889519963,3343747⟩,
  ⟨264,265,14,.progression 20,4540547642,5190077⟩,
  ⟨265,266,14,.progression 20,2820837508,3189264⟩,
  ⟨266,267,14,.progression 20,3232649188,3626015⟩,
  ⟨267,269,14,.progression 20,2570154093,2866893⟩,
  ⟨269,270,14,.progression 19,3448703366,3822426⟩,
  ⟨270,271,14,.progression 19,3442025941,3740294⟩,
  ⟨271,273,14,.progression 19,3298500752,3529563⟩,
  ⟨273,274,14,.progression 19,3431174772,3617257⟩,
  ⟨274,275,14,.progression 19,3142309846,3273657⟩,
  ⟨275,277,14,.progression 19,3138780137,3240049⟩,
  ⟨277,278,14,.progression 19,3122480981,3199922⟩,
  ⟨278,279,14,.progression 19,3106699446,3169191⟩,
  ⟨279,281,14,.progression 19,3421109435,3482094⟩,
  ⟨281,282,13,.progression 19,2841725958,2893792⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 5280 2423 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 2423 5280 51317123498 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨282,283,13,.progression 19,3340290539,3413560⟩,
  ⟨283,284,13,.progression 19,3098354390,3184423⟩,
  ⟨284,286,13,.progression 19,3161511200,3274599⟩,
  ⟨286,287,13,.progression 19,3476609934,3640293⟩,
  ⟨287,288,13,.progression 19,2972174067,3153404⟩,
  ⟨288,290,12,.progression 19,3347461257,3606639⟩,
  ⟨290,291,11,.progression 19,2643441680,2898921⟩,
  ⟨291,320,11,.progression 19,3521991088,3943318⟩,
  ⟨320,322,11,.progression 19,2924001560,3351134⟩,
  ⟨322,323,11,.progression 19,2940576175,3450546⟩,
  ⟨323,325,10,.progression 19,3479856191,4193423⟩,
  ⟨325,326,10,.progression 19,3380389827,4199236⟩,
  ⟨326,327,10,.progression 19,3171516033,4059546⟩,
  ⟨327,328,10,.progression 19,2975959878,3929557⟩,
  ⟨328,330,10,.progression 19,3015687200,4112520⟩,
  ⟨330,331,9,.progression 19,3042080941,4295034⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 11515 5280 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 5280 11515 50550608113 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨331,332,9,.progression 19,2956667758,4329805⟩,
  ⟨332,334,9,.progression 19,3365153242,5110650⟩,
  ⟨334,335,9,.progression 19,3125347524,4928626⟩,
  ⟨335,336,9,.progression 19,3033302722,4972801⟩,
  ⟨336,340,8,.progression 19,2940662869,5020792⟩,
  ⟨340,341,8,.progression 19,3343380144,5942923⟩,
  ⟨341,345,8,.progression 19,3196528143,5923393⟩,
  ⟨345,349,8,.progression 19,2868059442,5547723⟩,
  ⟨349,352,8,.progression 19,3102128772,6256523⟩,
  ⟨352,384,8,.progression 19,3140637147,6607565⟩,
  ⟨384,389,7,.progression 19,2865981969,6315275⟩,
  ⟨389,394,7,.progression 19,3150744695,7246428⟩,
  ⟨394,398,7,.progression 19,3187005104,7678441⟩,
  ⟨398,402,7,.progression 19,3190749654,8042138⟩,
  ⟨402,407,7,.progression 19,3131894400,8265794⟩,
  ⟨407,411,7,.progression 19,2896486716,7988447⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 25123 11515 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 11515 25123 49594907625 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨411,418,7,.progression 19,3094405452,8938691⟩,
  ⟨418,452,7,.progression 19,2941499859,8882918⟩,
  ⟨452,458,6,.progression 18,3246118607,10257485⟩,
  ⟨458,463,6,.progression 18,2928934466,9681025⟩,
  ⟨463,470,6,.progression 18,2991085039,10336961⟩,
  ⟨470,475,6,.progression 18,3359902788,12155630⟩,
  ⟨475,482,6,.progression 18,3023929919,11446656⟩,
  ⟨482,516,6,.geometry,3076215285,11171848⟩,
  ⟨516,522,5,.geometry,2996174145,10329220⟩,
  ⟨522,528,5,.geometry,3017150670,9870672⟩,
  ⟨528,533,5,.geometry,3316228297,10279574⟩,
  ⟨533,540,5,.geometry,2911856019,8557579⟩,
  ⟨540,546,5,.geometry,2978231292,8301402⟩,
  ⟨546,581,5,.geometry,3117002190,8233346⟩,
  ⟨581,589,5,.geometry,3118406418,7804799⟩,
  ⟨589,596,5,.geometry,3049834687,7229109⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 54829 25123 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 25123 54829 49320452048 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨596,604,5,.geometry,3167324919,7109129⟩,
  ⟨604,611,5,.geometry,3119367145,6635085⟩,
  ⟨611,647,4,.geometry,2996259493,6032613⟩,
  ⟨647,654,4,.geometry,3051616505,5827550⟩,
  ⟨654,662,4,.geometry,3004789119,5442793⟩,
  ⟨662,674,4,.geometry,3192728904,5479048⟩,
  ⟨674,716,4,.geometry,3074927027,4997995⟩,
  ⟨716,728,4,.geometry,3152828485,4852401⟩,
  ⟨728,769,4,.geometry,3099316966,4518802⟩,
  ⟨769,782,4,.geometry,3060138194,4221801⟩,
  ⟨782,795,4,.geometry,3196708390,4174245⟩,
  ⟨795,837,4,.geometry,3103891245,3836411⟩,
  ⟨837,852,3,.geometry,3123012836,3651454⟩,
  ⟨852,866,3,.geometry,3128258901,3465612⟩,
  ⟨866,910,3,.geometry,3115231622,3270287⟩,
  ⟨910,924,3,.geometry,3104906127,3088063⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 119674 54829 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 54829 119674 49767909167 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨924,968,3,.geometry,3208367945,3023128⟩,
  ⟨968,981,3,.geometry,3149290600,2809135⟩,
  ⟨981,1024,3,.geometry,3197980386,2699789⟩,
  ⟨1024,1037,3,.geometry,3098811540,2477247⟩,
  ⟨1037,1051,3,.geometry,3260914978,2465238⟩,
  ⟨1051,1097,3,.geometry,3132480951,2240274⟩,
  ⟨1097,1155,2,.geometry,3115292613,2110567⟩,
  ⟨1155,1182,2,.geometry,3221531942,2067887⟩,
  ⟨1182,1238,2,.geometry,3192582866,1942443⟩,
  ⟨1238,1291,2,.geometry,3216297744,1855087⟩,
  ⟨1291,1345,2,.geometry,3163374234,1728253⟩,
  ⟨1345,1372,2,.geometry,3263657230,1688614⟩,
  ⟨1372,1377,2,.geometry,3194892137,1564278⟩,
  ⟨1377,1410,1,.geometry,3177434175,1474821⟩,
  ⟨1410,1415,1,.geometry,3257009287,1430958⟩,
  ⟨1415,1420,1,.geometry,3179097838,1323202⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 261220 119674 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 119674 261220 51061917387 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1420,1425,1,.geometry,3268609819,1287769⟩,
  ⟨1425,1429,1,.geometry,3198463403,1192865⟩,
  ⟨1429,1433,1,.geometry,3196923913,1127958⟩,
  ⟨1433,1439,1,.geometry,3308423086,1104043⟩,
  ⟨1439,1443,1,.geometry,3325696892,1049489⟩,
  ⟨1443,1476,1,.geometry,3290789282,981224⟩,
  ⟨1476,1480,1,.geometry,3289138150,926774⟩,
  ⟨1480,1485,1,.geometry,3261862088,867916⟩,
  ⟨1485,1490,0,.geometry,3286469541,828983⟩,
  ⟨1490,1495,0,.geometry,3349678716,799952⟩,
  ⟨1495,1499,0,.geometry,3350921668,757844⟩,
  ⟨1499,1539,0,.geometry,3287970369,703840⟩,
  ⟨1539,1544,0,.geometry,3359320351,680881⟩,
  ⟨1544,1549,0,.geometry,3366826496,645580⟩,
  ⟨1549,1554,0,.geometry,3371249177,611499⟩,
  ⟨1554,1600,0,.geometry,3351515758,574641⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 570199 261220 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 261220 570199 52877999967 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1600,1605,0,.geometry,3412207476,553127⟩,
  ⟨1605,1610,0,.geometry,3389456546,519291⟩,
  ⟨1610,1615,0,.geometry,3399279701,491773⟩,
  ⟨1615,1666,0,.geometry,3441485235,470161⟩,
  ⟨1666,1671,0,.geometry,3469512377,447405⟩,
  ⟨1671,1676,0,.geometry,3453703305,420170⟩,
  ⟨1676,1729,21,.geometry,3512469647,403704⟩,
  ⟨1729,1734,21,.geometry,3496121115,380518⟩,
  ⟨1734,1739,21,.geometry,3514254148,362079⟩,
  ⟨1739,1795,21,.geometry,3510855850,342384⟩,
  ⟨1795,1800,21,.geometry,3513840266,324216⟩,
  ⟨1800,1856,21,.geometry,3530294104,308053⟩,
  ⟨1856,1861,21,.geometry,3517706124,290336⟩,
  ⟨1861,1920,21,.geometry,3584832661,279707⟩,
  ⟨1920,1925,21,.geometry,3612935772,266331⟩,
  ⟨1925,1926,21,.geometry,68495590,4902⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 1186504 570199 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 570199 1186504 52433314074 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1926,1985,21,.off,3491196512,0⟩,
  ⟨1985,1991,21,.off,3623517774,0⟩,
  ⟨1991,2051,21,.off,3616467988,0⟩,
  ⟨2051,2058,21,.off,3667161277,0⟩,
  ⟨2058,2122,21,.off,3704627769,0⟩,
  ⟨2122,2180,21,.off,3660474888,0⟩,
  ⟨2180,2184,21,.off,3735792942,0⟩,
  ⟨2184,2244,21,.off,3752197120,0⟩,
  ⟨2244,2306,21,.off,3776363549,0⟩,
  ⟨2306,2369,21,.off,3850326414,0⟩,
  ⟨2369,2433,21,.off,3850544146,0⟩,
  ⟨2433,2497,21,.off,3885586372,0⟩,
  ⟨2497,2561,21,.off,3922824746,0⟩,
  ⟨2561,2625,21,.off,3953834600,0⟩,
  ⟨2625,2689,21,.off,4018830020,0⟩,
  ⟨2689,2754,21,.off,4068391811,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 2587549 1186504 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 1186504 2587549 60578137928 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private def rowsL14 : List IndexedBlock := [
  ⟨2754,2819,21,.off,4117546311,0⟩,
  ⟨2819,2884,20,.off,4172570775,0⟩,
  ⟨2884,3009,20,.off,4165829729,0⟩,
  ⟨3009,3076,20,.off,4212997946,0⟩,
  ⟨3076,3203,20,.off,4268275705,0⟩,
  ⟨3203,3328,20,.off,4279512948,0⟩,
  ⟨3328,3396,20,.off,4293026723,0⟩,
  ⟨3396,3530,20,.off,4355863999,0⟩,
  ⟨3530,3531,20,.off,4368930067,0⟩,
  ⟨3531,3532,20,.off,4444086903,0⟩,
  ⟨3532,3534,20,.off,4453204536,0⟩,
  ⟨3534,3535,20,.off,4528401169,0⟩,
  ⟨3535,3536,20,.off,4564637769,0⟩,
  ⟨3536,3537,20,.off,1628131790,0⟩]
private theorem checkedL14 : indexedCheck Publication.point pick params 4963147 2587549 rowsL14 = true := by decide +kernel
private theorem L14 (atoms : Atoms) : Ideal.Paid params 2587549 4963147 57853016370 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL14).2⟩

private theorem M116_517 (atoms : Atoms) : Ideal.Paid params 116 517 129108199036 [] :=
  Ideal.Paid.append (o := params) (a := 116) (b := 242) (c := 517)
    (x := 66762653173) (y := 62345545863) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M59_517 (atoms : Atoms) : Ideal.Paid params 59 517 216879804521 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 116) (c := 517)
    (x := 87771605485) (y := 129108199036) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M116_517 atoms)

private theorem M517_2423 (atoms : Atoms) : Ideal.Paid params 517 2423 113980841908 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 1115) (c := 2423)
    (x := 59525288822) (y := 54455553086) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M2423_11515 (atoms : Atoms) : Ideal.Paid params 2423 11515 101867731611 [] :=
  Ideal.Paid.append (o := params) (a := 2423) (b := 5280) (c := 11515)
    (x := 51317123498) (y := 50550608113) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M517_11515 (atoms : Atoms) : Ideal.Paid params 517 11515 215848573519 [] :=
  Ideal.Paid.append (o := params) (a := 517) (b := 2423) (c := 11515)
    (x := 113980841908) (y := 101867731611) (xs := []) (ys := [])
    (by decide) (by decide) (M517_2423 atoms) (M2423_11515 atoms)

private theorem M59_11515 (atoms : Atoms) : Ideal.Paid params 59 11515 432728378040 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 517) (c := 11515)
    (x := 216879804521) (y := 215848573519) (xs := []) (ys := [])
    (by decide) (by decide) (M59_517 atoms) (M517_11515 atoms)

private theorem M11515_54829 (atoms : Atoms) : Ideal.Paid params 11515 54829 98915359673 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 25123) (c := 54829)
    (x := 49594907625) (y := 49320452048) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M54829_261220 (atoms : Atoms) : Ideal.Paid params 54829 261220 100829826554 [] :=
  Ideal.Paid.append (o := params) (a := 54829) (b := 119674) (c := 261220)
    (x := 49767909167) (y := 51061917387) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M11515_261220 (atoms : Atoms) : Ideal.Paid params 11515 261220 199745186227 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 54829) (c := 261220)
    (x := 98915359673) (y := 100829826554) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_54829 atoms) (M54829_261220 atoms)

private theorem M261220_1186504 (atoms : Atoms) : Ideal.Paid params 261220 1186504 105311314041 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 570199) (c := 1186504)
    (x := 52877999967) (y := 52433314074) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M1186504_4963147 (atoms : Atoms) : Ideal.Paid params 1186504 4963147 118431154298 [] :=
  Ideal.Paid.append (o := params) (a := 1186504) (b := 2587549) (c := 4963147)
    (x := 60578137928) (y := 57853016370) (xs := []) (ys := [])
    (by decide) (by decide) (L13 atoms) (L14 atoms)

private theorem M261220_4963147 (atoms : Atoms) : Ideal.Paid params 261220 4963147 223742468339 [] :=
  Ideal.Paid.append (o := params) (a := 261220) (b := 1186504) (c := 4963147)
    (x := 105311314041) (y := 118431154298) (xs := []) (ys := [])
    (by decide) (by decide) (M261220_1186504 atoms) (M1186504_4963147 atoms)

private theorem M11515_4963147 (atoms : Atoms) : Ideal.Paid params 11515 4963147 423487654566 [] :=
  Ideal.Paid.append (o := params) (a := 11515) (b := 261220) (c := 4963147)
    (x := 199745186227) (y := 223742468339) (xs := []) (ys := [])
    (by decide) (by decide) (M11515_261220 atoms) (M261220_4963147 atoms)

private theorem M59_4963147 (atoms : Atoms) : Ideal.Paid params 59 4963147 856216032606 [] :=
  Ideal.Paid.append (o := params) (a := 59) (b := 11515) (c := 4963147)
    (x := 432728378040) (y := 423487654566) (xs := []) (ys := [])
    (by decide) (by decide) (M59_11515 atoms) (M11515_4963147 atoms)

private theorem budget : ticks 142906106122 ≤ params.sharpMainLo - ticks 856216032606 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 142906106122 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 856216032606) (amount := 142906106122)
    valid logRange (M59_4963147 atoms) budget

end Ideal.G640
