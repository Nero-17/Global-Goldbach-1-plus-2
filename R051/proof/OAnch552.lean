import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G552 and Blocks.VerifiedGroups.V552. -/
namespace Ideal.G552

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨48797943759199788,51140245059641377,43,1080924⟩
def heads : Array DesignQuote := #[
  ⟨1,4,2318438177600104083,773596940583214627,7358118327531998071582146⟩,
  ⟨1,5,4491661571671785595,1225369432131154926,6835114818957419777278513⟩,
  ⟨2,5,5781179636206861460,1385774047107726988,6708872592749762947619015⟩,
  ⟨2,6,10535036877784682093,2177264224013486441,6313238473116838418953983⟩,
  ⟨2,7,16990424317775230166,3194513744307949768,5995378582129702472847034⟩,
  ⟨2,8,25431631077696452598,4456384917073876990,5759904040063797120121769⟩,
  ⟨2,9,36145769399076309352,5976687029144334616,5590697883670672665804268⟩,
  ⟨2,10,48946243159894267022,7742346827520800535,5444365811539153564226322⟩,
  ⟨2,11,64212222396671721841,9770648526948736486,5331439719968196467410856⟩,
  ⟨2,12,81885332112659466289,12056818235489937248,5236569213958316696151552⟩,
  ⟨3,12,135443210125249896390,17334520737120640140,5082483709799630648014323⟩,
  ⟨4,12,232585651180654352693,25766446043410258054,5035360540993227071318279⟩,
  ⟨5,12,390226113696007778022,37904768654303801084,5014491043681523033482467⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨23,24,12,.progression 9,11992204297,307104182⟩,
  ⟨24,25,13,.geometry,0,0⟩,
  ⟨25,27,12,.progression 9,10954367599,259581773⟩,
  ⟨27,28,13,.geometry,0,0⟩,
  ⟨28,29,13,.geometry,0,0⟩,
  ⟨29,31,12,.progression 8,9697035188,207553907⟩,
  ⟨31,32,13,.geometry,0,0⟩,
  ⟨32,33,13,.geometry,0,0⟩,
  ⟨33,35,12,.progression 8,8699886704,170119794⟩,
  ⟨35,66,12,.progression 7,8414156580,160083170⟩,
  ⟨66,67,13,.geometry,0,0⟩,
  ⟨67,70,12,.progression 7,7654180823,134560426⟩,
  ⟨70,72,12,.progression 7,7218508390,120992846⟩,
  ⟨72,75,12,.progression 7,7020977347,115135736⟩,
  ⟨75,76,13,.geometry,0,0⟩,
  ⟨76,79,12,.progression 6,6485266778,99577296⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 81 43 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 43 81 79711292836 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨79,80,12,.progression 6,6172645518,91082161⟩,
  ⟨80,81,13,.geometry,0,0⟩,
  ⟨81,82,12,.progression 5,5754135226,80065063⟩,
  ⟨82,83,13,.geometry,0,0⟩,
  ⟨83,84,12,.progression 5,5279616160,68454592⟩,
  ⟨84,85,11,.progression 5,10044009249,125207355⟩,
  ⟨85,86,11,.progression 5,9485602440,113184586⟩,
  ⟨86,87,11,.progression 4,4532624226,52122906⟩,
  ⟨87,88,13,.geometry,0,0⟩,
  ⟨88,89,13,.geometry,0,0⟩,
  ⟨89,90,11,.progression 4,7941980779,82281118⟩,
  ⟨90,91,11,.progression 4,3739133288,37030245⟩,
  ⟨91,92,11,.progression 4,3684696286,36095965⟩,
  ⟨92,93,11,.progression 3,6832604468,62989966⟩,
  ⟨93,94,11,.progression 3,3264679931,29041370⟩,
  ⟨94,95,11,.progression 3,3145510248,27195290⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 166 81 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 81 166 70681988436 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨95,96,11,.progression 3,6034355823,50571116⟩,
  ⟨96,97,11,.progression 2,5700315186,45695143⟩,
  ⟨97,98,13,.geometry,0,0⟩,
  ⟨98,99,11,.progression 2,10533708652,79170592⟩,
  ⟨99,128,13,.geometry,0,0⟩,
  ⟨128,129,11,.progression 1,2435197150,17191456⟩,
  ⟨129,130,11,.progression 1,6818491162,45587236⟩,
  ⟨130,131,11,.progression 1,6497310113,41860887⟩,
  ⟨131,132,11,.progression 1,2052180707,12703010⟩,
  ⟨132,133,11,.progression 1,3965120179,23946333⟩,
  ⟨133,134,11,.progression 0,5683035096,33210447⟩,
  ⟨134,135,11,.progression 0,3660578305,20796247⟩,
  ⟨135,136,11,.progression 0,1762519032,9713053⟩,
  ⟨136,137,11,.progression 0,6631582512,34853443⟩,
  ⟨137,138,10,.progression 0,1564436995,7874012⟩,
  ⟨138,139,10,.progression 0,4514047162,22101819⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 353 166 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 166 353 68298152868 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨139,140,10,.progression 0,4324344964,20559859⟩,
  ⟨140,141,10,.progression 0,4114314023,18933366⟩,
  ⟨141,142,10,.progression 16,3936984502,17537937⟩,
  ⟨142,143,10,.progression 16,3744980494,16039227⟩,
  ⟨143,144,10,.progression 16,4766865297,19703956⟩,
  ⟨144,145,10,.progression 16,5667359243,22572863⟩,
  ⟨145,146,10,.progression 16,3220056675,12336383⟩,
  ⟨146,147,10,.progression 16,3107813773,11621126⟩,
  ⟨147,148,10,.progression 16,2966092694,10755039⟩,
  ⟨148,149,10,.progression 16,2823892160,9929159⟩,
  ⟨149,150,10,.progression 16,4518586107,15507204⟩,
  ⟨150,151,10,.progression 16,5163317325,17241014⟩,
  ⟨151,152,10,.progression 16,4084137380,13273927⟩,
  ⟨152,153,10,.progression 16,3921204380,12498416⟩,
  ⟨153,154,10,.progression 16,2988945801,9327705⟩,
  ⟨154,155,10,.progression 15,4269432691,13010275⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 759 353 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 353 759 63859174965 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨155,156,10,.progression 15,2736674460,8125333⟩,
  ⟨156,157,10,.progression 15,4539934793,13034451⟩,
  ⟨157,158,10,.progression 15,3106275154,8693986⟩,
  ⟨158,159,10,.progression 15,3579957331,9795697⟩,
  ⟨159,160,10,.progression 15,3409795044,9096514⟩,
  ⟨160,161,10,.progression 15,3795981580,9902524⟩,
  ⟨161,162,10,.progression 15,4655450434,11898392⟩,
  ⟨162,163,10,.progression 15,3944500414,9896449⟩,
  ⟨163,192,10,.progression 15,2834799798,7009968⟩,
  ⟨192,193,10,.progression 15,3604606395,8791594⟩,
  ⟨193,194,10,.progression 15,3450183079,8327101⟩,
  ⟨194,195,10,.progression 15,3740195925,8961972⟩,
  ⟨195,196,10,.progression 15,2366362474,5628897⟩,
  ⟨196,197,10,.progression 14,5262326505,12410136⟩,
  ⟨197,198,10,.progression 14,3231537653,7472392⟩,
  ⟨198,199,10,.progression 14,4470593640,10167938⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1643 759 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 759 1643 58878388023 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨199,200,9,.progression 14,3273961704,7329771⟩,
  ⟨200,201,9,.progression 14,3138916633,6956601⟩,
  ⟨201,202,9,.progression 14,3294897126,7237663⟩,
  ⟨202,256,9,.progression 14,3152233360,6882558⟩,
  ⟨256,257,9,.progression 14,4109216779,8938332⟩,
  ⟨257,258,9,.progression 14,2891082904,6280449⟩,
  ⟨258,260,9,.progression 14,3753777032,8164209⟩,
  ⟨260,261,9,.progression 14,4065907679,8875861⟩,
  ⟨261,262,9,.progression 14,2974818718,6533265⟩,
  ⟨262,264,9,.progression 14,3060060332,6779598⟩,
  ⟨264,265,8,.progression 14,4815181373,10784888⟩,
  ⟨265,266,8,.progression 14,2995027115,6807702⟩,
  ⟨266,267,8,.progression 14,3436354763,7938994⟩,
  ⟨267,269,8,.progression 14,2735601060,6440348⟩,
  ⟨269,270,8,.progression 14,3675140751,8817390⟩,
  ⟨270,271,8,.progression 14,3673336261,9024185⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3577 1643 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1643 3577 55169305404 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨271,273,7,.progression 14,3522610909,8857084⟩,
  ⟨273,274,7,.progression 14,3665984398,9480892⟩,
  ⟨274,275,7,.progression 14,3358903135,8939164⟩,
  ⟨275,277,7,.progression 14,3356699423,9197269⟩,
  ⟨277,278,7,.progression 14,3340999478,9454186⟩,
  ⟨278,279,7,.progression 14,3325857566,9721596⟩,
  ⟨279,281,7,.progression 14,3664579494,11099950⟩,
  ⟨281,282,7,.progression 14,3046249351,9540294⟩,
  ⟨282,283,6,.progression 14,3582647512,11651537⟩,
  ⟨283,284,6,.progression 14,3323534245,11217087⟩,
  ⟨284,286,6,.progression 14,3391678391,11879030⟩,
  ⟨286,287,6,.progression 14,3730222070,13614874⟩,
  ⟨287,288,6,.progression 14,3189442570,12136311⟩,
  ⟨288,290,6,.progression 14,3595645038,14238760⟩,
  ⟨290,291,5,.progression 14,2840301734,11722714⟩,
  ⟨291,320,5,.progression 14,3786539039,16316875⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7797 3577 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3577 7797 54900961976 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨320,322,5,.progression 14,3145656603,14176092⟩,
  ⟨322,323,5,.progression 14,3165479908,14880389⟩,
  ⟨323,325,5,.progression 14,3749388461,18426517⟩,
  ⟨325,326,5,.progression 14,3647709737,18793562⟩,
  ⟨326,327,5,.progression 14,3427362926,18458242⟩,
  ⟨327,328,5,.progression 14,3220942590,18128533⟩,
  ⟨328,330,5,.progression 14,3269122494,19227753⟩,
  ⟨330,331,5,.progression 14,3303875775,20338031⟩,
  ⟨331,332,4,.progression 13,3217578141,20701929⟩,
  ⟨332,334,4,.progression 13,3664797088,24631501⟩,
  ⟨334,335,4,.progression 13,3406274426,23931417⟩,
  ⟨335,336,4,.progression 13,3308655488,24312748⟩,
  ⟨336,340,4,.progression 13,3212514820,24704352⟩,
  ⟨340,341,4,.geometry,3658897549,27158321⟩,
  ⟨341,345,4,.geometry,3504739849,24636187⟩,
  ⟨345,349,4,.geometry,3150856993,20949611⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 17007 7797 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7797 17007 54387308033 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨349,352,4,.geometry,3414817725,21513711⟩,
  ⟨352,384,4,.geometry,3464420063,20673230⟩,
  ⟨384,389,4,.geometry,3171501165,17855588⟩,
  ⟨389,394,3,.geometry,3490224892,18666686⟩,
  ⟨394,398,3,.geometry,3533993961,17880713⟩,
  ⟨398,402,3,.geometry,3541791518,16980923⟩,
  ⟨402,407,3,.geometry,3480266563,15792822⟩,
  ⟨407,411,3,.geometry,3222177407,13871312⟩,
  ⟨411,418,3,.geometry,3446454503,14034625⟩,
  ⟨418,452,3,.geometry,3280055477,12660533⟩,
  ⟨452,458,3,.geometry,3628066858,13240517⟩,
  ⟨458,463,3,.geometry,3282281359,11326985⟩,
  ⟨463,470,2,.geometry,3356967254,10973160⟩,
  ⟨470,475,2,.geometry,3770767664,11675828⟩,
  ⟨475,482,2,.geometry,3393593120,9959234⟩,
  ⟨482,516,2,.geometry,3452150268,9594230⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 37114 17007 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 17007 37114 55166229894 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨516,522,2,.geometry,3366364736,8870593⟩,
  ⟨522,528,2,.geometry,3394815803,8476799⟩,
  ⟨528,533,2,.geometry,3737084039,8827958⟩,
  ⟨533,540,1,.geometry,3283983920,7349132⟩,
  ⟨540,546,1,.geometry,3361314169,7129131⟩,
  ⟨546,581,1,.geometry,3520671778,7070685⟩,
  ⟨581,589,1,.geometry,3525114274,6702655⟩,
  ⟨589,596,1,.geometry,3450530883,6208261⟩,
  ⟨596,604,1,.geometry,3586630354,6105223⟩,
  ⟨604,611,1,.geometry,3535521381,5698121⟩,
  ⟨611,647,1,.geometry,3402138385,5180726⟩,
  ⟨647,654,1,.geometry,3475063137,5004621⟩,
  ⟨654,662,1,.geometry,3432031796,4674197⟩,
  ⟨662,674,1,.geometry,3658313727,4705332⟩,
  ⟨674,716,0,.geometry,3525483155,4292211⟩,
  ⟨716,728,0,.geometry,3614538549,4167177⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 81003 37114 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 37114 81003 55970062908 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨728,769,0,.geometry,3552935834,3880686⟩,
  ⟨769,782,0,.geometry,3507765500,3625626⟩,
  ⟨782,795,0,.geometry,3664045411,3584785⟩,
  ⟨795,837,0,.geometry,3557400383,3294658⟩,
  ⟨837,852,0,.geometry,3579513908,3135820⟩,
  ⟨852,866,0,.geometry,3593984269,2976222⟩,
  ⟨866,910,0,.geometry,3587759775,2808479⟩,
  ⟨910,924,0,.geometry,3584947840,2651987⟩,
  ⟨924,968,0,.geometry,3714146390,2596223⟩,
  ⟨968,981,0,.geometry,3655820808,2412448⟩,
  ⟨981,1024,0,.geometry,3722979188,2318544⟩,
  ⟨1024,1037,0,.geometry,3618104424,2127428⟩,
  ⟨1037,1051,16,.geometry,3815673495,2117115⟩,
  ⟨1051,1097,16,.geometry,3660772172,1923918⟩,
  ⟨1097,1155,16,.geometry,3641759859,1812528⟩,
  ⟨1155,1182,16,.geometry,3771819946,1775875⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 176807 81003 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 81003 176807 58272471544 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1182,1238,16,.geometry,3743929793,1668146⟩,
  ⟨1238,1291,16,.geometry,3778011313,1593125⟩,
  ⟨1291,1345,16,.geometry,3722350573,1484202⟩,
  ⟨1345,1372,16,.geometry,3847347004,1450161⟩,
  ⟨1372,1377,16,.geometry,3773490026,1343383⟩,
  ⟨1377,1410,16,.geometry,3762740100,1266558⟩,
  ⟨1410,1415,16,.geometry,3868469216,1228890⟩,
  ⟨1415,1420,16,.geometry,3787389238,1136350⟩,
  ⟨1420,1425,16,.geometry,3906425255,1105921⟩,
  ⟨1425,1429,16,.geometry,3835141911,1024419⟩,
  ⟨1429,1433,16,.geometry,3846422341,968678⟩,
  ⟨1433,1439,16,.geometry,3994683828,948141⟩,
  ⟨1439,1443,16,.geometry,4030240443,901291⟩,
  ⟨1443,1476,16,.geometry,4003176991,842666⟩,
  ⟨1476,1480,16,.geometry,4016849336,795905⟩,
  ⟨1480,1481,16,.geometry,748397706,142857⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 371183 176807 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 176807 371183 58682965767 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1481,1485,16,.off,3250784870,0⟩,
  ⟨1485,1490,16,.off,4059773965,0⟩,
  ⟨1490,1495,16,.off,4170499746,0⟩,
  ⟨1495,1499,16,.off,4205747073,0⟩,
  ⟨1499,1539,16,.off,4161318601,0⟩,
  ⟨1539,1544,16,.off,4287972778,0⟩,
  ⟨1544,1549,16,.off,4335816924,0⟩,
  ⟨1549,1554,16,.off,4381168434,0⟩,
  ⟨1554,1600,15,.off,4366673286,0⟩,
  ⟨1600,1605,15,.off,4455825459,0⟩,
  ⟨1605,1610,15,.off,4436509077,0⟩,
  ⟨1610,1615,15,.off,4460290601,0⟩,
  ⟨1615,1666,15,.off,4527055224,0⟩,
  ⟨1666,1671,15,.off,4575831056,0⟩,
  ⟨1671,1676,15,.off,4567282136,0⟩,
  ⟨1676,1729,15,.off,4664993422,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 802322 371183 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 371183 802322 68907542652 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1729,1734,15,.off,4677288561,0⟩,
  ⟨1734,1739,15,.off,4737203865,0⟩,
  ⟨1739,1795,15,.off,4769583561,0⟩,
  ⟨1795,1800,15,.off,4812194838,0⟩,
  ⟨1800,1856,15,.off,4875093276,0⟩,
  ⟨1856,1861,15,.off,4899146025,0⟩,
  ⟨1861,3522,15,.off,557375938,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 1080924 802322 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 802322 1080924 29327886064 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M81_353 (atoms : Atoms) : Ideal.Paid params 81 353 138980141304 [] :=
  Ideal.Paid.append (o := params) (a := 81) (b := 166) (c := 353)
    (x := 70681988436) (y := 68298152868) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M43_353 (atoms : Atoms) : Ideal.Paid params 43 353 218691434140 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 81) (c := 353)
    (x := 79711292836) (y := 138980141304) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M81_353 atoms)

private theorem M353_1643 (atoms : Atoms) : Ideal.Paid params 353 1643 122737562988 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 759) (c := 1643)
    (x := 63859174965) (y := 58878388023) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M1643_7797 (atoms : Atoms) : Ideal.Paid params 1643 7797 110070267380 [] :=
  Ideal.Paid.append (o := params) (a := 1643) (b := 3577) (c := 7797)
    (x := 55169305404) (y := 54900961976) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M353_7797 (atoms : Atoms) : Ideal.Paid params 353 7797 232807830368 [] :=
  Ideal.Paid.append (o := params) (a := 353) (b := 1643) (c := 7797)
    (x := 122737562988) (y := 110070267380) (xs := []) (ys := [])
    (by decide) (by decide) (M353_1643 atoms) (M1643_7797 atoms)

private theorem M43_7797 (atoms : Atoms) : Ideal.Paid params 43 7797 451499264508 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 353) (c := 7797)
    (x := 218691434140) (y := 232807830368) (xs := []) (ys := [])
    (by decide) (by decide) (M43_353 atoms) (M353_7797 atoms)

private theorem M17007_81003 (atoms : Atoms) : Ideal.Paid params 17007 81003 111136292802 [] :=
  Ideal.Paid.append (o := params) (a := 17007) (b := 37114) (c := 81003)
    (x := 55166229894) (y := 55970062908) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M7797_81003 (atoms : Atoms) : Ideal.Paid params 7797 81003 165523600835 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 17007) (c := 81003)
    (x := 54387308033) (y := 111136292802) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M17007_81003 atoms)

private theorem M81003_371183 (atoms : Atoms) : Ideal.Paid params 81003 371183 116955437311 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 176807) (c := 371183)
    (x := 58272471544) (y := 58682965767) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M371183_1080924 (atoms : Atoms) : Ideal.Paid params 371183 1080924 98235428716 [] :=
  Ideal.Paid.append (o := params) (a := 371183) (b := 802322) (c := 1080924)
    (x := 68907542652) (y := 29327886064) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M81003_1080924 (atoms : Atoms) : Ideal.Paid params 81003 1080924 215190866027 [] :=
  Ideal.Paid.append (o := params) (a := 81003) (b := 371183) (c := 1080924)
    (x := 116955437311) (y := 98235428716) (xs := []) (ys := [])
    (by decide) (by decide) (M81003_371183 atoms) (M371183_1080924 atoms)

private theorem M7797_1080924 (atoms : Atoms) : Ideal.Paid params 7797 1080924 380714466862 [] :=
  Ideal.Paid.append (o := params) (a := 7797) (b := 81003) (c := 1080924)
    (x := 165523600835) (y := 215190866027) (xs := []) (ys := [])
    (by decide) (by decide) (M7797_81003 atoms) (M81003_1080924 atoms)

private theorem M43_1080924 (atoms : Atoms) : Ideal.Paid params 43 1080924 832213731370 [] :=
  Ideal.Paid.append (o := params) (a := 43) (b := 7797) (c := 1080924)
    (x := 451499264508) (y := 380714466862) (xs := []) (ys := [])
    (by decide) (by decide) (M43_7797 atoms) (M7797_1080924 atoms)

private theorem budget : ticks 167321222283 ≤ params.sharpMainLo - ticks 832213731370 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 167321222283 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 832213731370) (amount := 167321222283)
    valid logRange (M43_1080924 atoms) budget

end Ideal.G552
