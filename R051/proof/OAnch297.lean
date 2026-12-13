import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G297 and Blocks.VerifiedGroups.V297. -/
namespace Ideal.G297

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2003960947334447,2028008478702460,29,237032⟩
def heads : Array DesignQuote := #[
  ⟨1,4,10108921220239230779,3373055726449141934,6501587619281998058078148⟩,
  ⟨1,5,19584671627048372055,5342884858036895425,6039464969872248196106907⟩,
  ⟨2,5,25207261795279512842,6042284864308502283,5927918123462998229424194⟩,
  ⟨2,6,45935162914277387658,9493359104115473779,5578338274448295208838191⟩,
  ⟨2,7,74082125718166249342,13928794586926550180,5297479250453576542726359⟩,
  ⟨2,8,110887716613574779320,19430835200130546014,5089415408693465809417207⟩,
  ⟨3,8,167301063501410392932,25338075769020187498,5021796169142620422417040⟩,
  ⟨4,8,247571600503682201110,32682513598591755291,5005687367932951274766364⟩,
  ⟨5,8,335885825739319401855,39797741654339654457,5000933951182557100049771⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17906989447,650716267⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16716579364,571460371⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13939043234,407014749⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12550334352,335671326⟩,
  ⟨22,24,7,.progression 5,11955061175,307338435⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10918996667,261292468⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86520497855 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9663805982,210578872⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8668349746,173476256⟩,
  ⟨35,66,7,.progression 4,8383102649,163624823⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7624410381,138752560⟩,
  ⟨70,72,7,.progression 3,7189471928,124869534⟩,
  ⟨72,75,7,.progression 3,6992272315,118877264⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6457459754,103409293⟩,
  ⟨79,80,7,.progression 3,6145360776,94968591⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5727547245,83603755⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68063941724 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5253815287,71679063⟩,
  ⟨84,85,7,.progression 1,9994566608,131102046⟩,
  ⟨85,86,7,.progression 1,9439533341,118511257⟩,
  ⟨86,87,7,.progression 1,4510861279,54753333⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 0,7905267627,87388592⟩,
  ⟨90,91,7,.progression 0,3722186477,39235825⟩,
  ⟨91,92,7,.progression 0,3668081501,38222384⟩,
  ⟨92,93,6,.progression 0,6800909698,66980091⟩,
  ⟨93,94,6,.progression 0,3249239309,30973681⟩,
  ⟨94,95,6,.progression 0,3130389264,29081123⟩,
  ⟨95,96,6,.progression 0,6004802159,54248122⟩,
  ⟨96,97,6,.progression 0,5671657184,49389853⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10478716190,85961861⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80687553155 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2421980122,18734564⟩,
  ⟨129,130,6,.progression 12,6780144601,49952343⟩,
  ⟨130,131,6,.progression 12,6459823399,46063847⟩,
  ⟨131,132,6,.progression 12,2039989131,14050351⟩,
  ⟨132,133,6,.progression 12,3941109536,26579356⟩,
  ⟨133,134,6,.progression 12,5647726961,37091442⟩,
  ⟨134,135,6,.progression 12,3637382094,23435275⟩,
  ⟨135,136,6,.progression 12,1751102083,11059593⟩,
  ⟨136,137,6,.progression 12,6587032964,40403794⟩,
  ⟨137,138,6,.progression 12,1553853968,9297691⟩,
  ⟨138,139,6,.progression 12,4484537426,26441099⟩,
  ⟨139,140,6,.progression 11,4297209304,24653914⟩,
  ⟨140,141,6,.progression 11,4089812372,22760663⟩,
  ⟨141,142,6,.progression 11,3914712118,21238943⟩,
  ⟨142,143,6,.progression 11,3725127553,19671675⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61722978182 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4743255743,24472851⟩,
  ⟨144,145,6,.progression 11,5641536763,28446449⟩,
  ⟨145,146,6,.progression 11,3206855058,15811554⟩,
  ⟨146,147,6,.progression 11,3096043192,15068769⟩,
  ⟨147,148,6,.progression 11,2956133270,14170936⟩,
  ⟨148,149,6,.progression 11,2815756073,13316856⟩,
  ⟨149,150,6,.progression 11,4507443200,21120452⟩,
  ⟨150,151,6,.progression 11,5153288436,23937563⟩,
  ⟨151,152,6,.progression 11,4078612937,18826797⟩,
  ⟨152,153,6,.progression 11,3917799606,18034526⟩,
  ⟨153,154,6,.progression 10,2988154917,13537618⟩,
  ⟨154,155,5,.progression 10,4268619387,19014864⟩,
  ⟨155,156,5,.progression 10,2736016837,12046260⟩,
  ⟨156,157,5,.progression 10,4538525224,19722038⟩,
  ⟨157,158,5,.progression 10,3105128950,13382389⟩,
  ⟨158,159,5,.progression 10,3578433495,15332387⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61617845397 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3408102964,14537764⟩,
  ⟨160,161,5,.progression 10,3793830979,16156930⟩,
  ⟨161,162,5,.progression 10,4652471655,19833849⟩,
  ⟨162,163,5,.progression 10,3941672881,16867578⟩,
  ⟨163,192,5,.progression 10,2832567123,12190628⟩,
  ⟨192,193,5,.progression 10,3601474653,15638592⟩,
  ⟨193,194,5,.progression 10,3446918513,15126838⟩,
  ⟨194,195,5,.progression 10,3736404889,16573208⟩,
  ⟨195,196,5,.progression 10,2363731906,10673476⟩,
  ⟨196,197,5,.progression 10,5255985964,24190566⟩,
  ⟨197,198,5,.progression 10,3227347855,15161109⟩,
  ⟨198,199,5,.progression 10,4464399619,21424271⟩,
  ⟨199,200,5,.progression 10,3270554305,16113347⟩,
  ⟨200,201,5,.progression 10,3139650044,15840483⟩,
  ⟨201,202,5,.progression 10,3300565128,17127889⟩,
  ⟨202,256,5,.progression 10,3162312480,16880247⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57862327733 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4128839512,22715582⟩,
  ⟨257,258,5,.progression 10,2909289744,16478007⟩,
  ⟨258,260,5,.progression 10,3784517867,22217422⟩,
  ⟨260,261,5,.progression 10,4106685475,24952767⟩,
  ⟨261,262,5,.progression 10,3010261620,18936407⟩,
  ⟨262,264,4,.progression 10,3102461171,20255815⟩,
  ⟨264,265,4,.progression 10,4884938358,33102196⟩,
  ⟨265,266,4,.progression 10,3041770976,21486377⟩,
  ⟨266,267,4,.progression 10,3493822114,25691574⟩,
  ⟨267,269,4,.progression 10,2784621923,21349593⟩,
  ⟨269,270,4,.progression 10,3745155880,29833948⟩,
  ⟨270,271,4,.progression 10,3748292021,31210807⟩,
  ⟨271,273,4,.progression 10,3601191761,31190563⟩,
  ⟨273,274,4,.progression 10,3757265407,34021574⟩,
  ⟨274,275,4,.progression 10,3451264682,32617337⟩,
  ⟨275,277,4,.progression 10,3457802046,34064205⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 57428304731 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3445446650,35530726⟩,
  ⟨278,279,3,.progression 10,3431017569,37013638⟩,
  ⟨279,281,3,.progression 10,3781901694,42799350⟩,
  ⟨281,282,3,.progression 9,3144925315,37161847⟩,
  ⟨282,283,3,.progression 9,3703412221,45729531⟩,
  ⟨283,284,3,.progression 9,3441369418,44315434⟩,
  ⟨284,286,3,.progression 9,3517980042,47210490⟩,
  ⟨286,287,3,.progression 9,3876728625,54433110⟩,
  ⟨287,288,3,.geometry,3321459782,47617444⟩,
  ⟨288,290,2,.geometry,3749625675,50939026⟩,
  ⟨290,291,2,.geometry,2962660296,38209191⟩,
  ⟨291,320,2,.geometry,3952388627,48327469⟩,
  ⟨320,322,2,.geometry,3285877579,38024668⟩,
  ⟨322,323,2,.geometry,3308988496,36361437⟩,
  ⟨323,325,2,.geometry,3922484317,40820770⟩,
  ⟨325,326,2,.geometry,3819464545,37518059⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 57347743041 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3588887470,33418687⟩,
  ⟨327,328,1,.geometry,3372705262,29777815⟩,
  ⟨328,330,1,.geometry,3423128061,28654439⟩,
  ⟨330,331,1,.geometry,3459498054,27398490⟩,
  ⟨331,332,1,.geometry,3371116527,25250749⟩,
  ⟨332,334,1,.geometry,3846959703,27292586⟩,
  ⟨334,335,1,.geometry,3582727022,24054870⟩,
  ⟨335,336,1,.geometry,3487356353,22141390⟩,
  ⟨336,340,1,.geometry,3393502679,20355921⟩,
  ⟨340,341,1,.geometry,3873650337,21983833⟩,
  ⟨341,345,1,.geometry,3719208669,19942243⟩,
  ⟨345,349,0,.geometry,3346037886,16958073⟩,
  ⟨349,352,0,.geometry,3623045670,17414694⟩,
  ⟨352,384,0,.geometry,3672192701,16734351⟩,
  ⟨384,389,0,.geometry,3358185073,14453556⟩,
  ⟨389,394,0,.geometry,3700068103,15110116⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 57179211383 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3752032789,14473895⟩,
  ⟨398,402,0,.geometry,3765941367,13745543⟩,
  ⟨402,407,0,.geometry,3706398313,12783812⟩,
  ⟨407,411,0,.geometry,3436947619,11228409⟩,
  ⟨411,418,0,.geometry,3682505238,11360606⟩,
  ⟨418,452,0,.geometry,3510727901,10248321⟩,
  ⟨452,458,0,.geometry,3890431978,10717801⟩,
  ⟨458,463,0,.geometry,3526390759,9168855⟩,
  ⟨463,470,0,.geometry,3618161974,8882445⟩,
  ⟨470,475,0,.geometry,4084663164,9451235⟩,
  ⟨475,482,12,.geometry,3679620168,8061704⟩,
  ⟨482,516,12,.geometry,3745945546,7766245⟩,
  ⟨516,522,12,.geometry,3655673605,7180483⟩,
  ⟨522,528,12,.geometry,3689554297,6861719⟩,
  ⟨528,533,12,.geometry,4065060644,7145974⟩,
  ⟨533,540,12,.geometry,3578221615,5948908⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 59543302932 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3669137726,5770825⟩,
  ⟨546,581,12,.geometry,3850446576,5723516⟩,
  ⟨581,589,12,.geometry,3862971032,5425607⟩,
  ⟨589,596,12,.geometry,3789093491,5025410⟩,
  ⟨596,604,12,.geometry,3947033079,4942006⟩,
  ⟨604,611,12,.geometry,3899325401,4612470⟩,
  ⟨611,647,12,.geometry,3761037098,4193654⟩,
  ⟨647,654,12,.geometry,3850810774,4051103⟩,
  ⟨654,662,12,.geometry,3812468843,3783636⟩,
  ⟨662,674,12,.geometry,4074357706,3808841⟩,
  ⟨674,716,12,.geometry,3947592095,3474432⟩,
  ⟨716,728,12,.geometry,4072822957,3373222⟩,
  ⟨728,769,12,.geometry,4029194155,3141317⟩,
  ⟨769,782,12,.geometry,4004919015,2934855⟩,
  ⟨782,795,12,.geometry,4212364484,2901797⟩,
  ⟨795,837,12,.geometry,4118880421,2666948⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 62968284492 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4175197520,2538375⟩,
  ⟨852,866,12,.geometry,4224324442,2409186⟩,
  ⟨866,910,12,.geometry,4250254160,2273405⟩,
  ⟨910,924,12,.geometry,4281357984,2146730⟩,
  ⟨924,968,11,.geometry,4448707755,2101593⟩,
  ⟨968,970,11,.geometry,668859493,305186⟩,
  ⟨970,981,11,.off,3714488159,0⟩,
  ⟨981,1024,11,.off,4469746686,0⟩,
  ⟨1024,1037,11,.off,4349131100,0⟩,
  ⟨1037,1051,11,.off,4596727672,0⟩,
  ⟨1051,1097,11,.off,4435533879,0⟩,
  ⟨1097,1155,11,.off,4438796899,0⟩,
  ⟨1155,1182,11,.off,4626106724,0⟩,
  ⟨1182,1238,11,.off,4621289091,0⟩,
  ⟨1238,1291,11,.off,4693983727,0⟩,
  ⟨1291,1345,11,.off,4656523879,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 66662803645 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4846876482,0⟩,
  ⟨1372,1377,11,.off,4788765541,0⟩,
  ⟨1377,1410,11,.off,4810362017,0⟩,
  ⟨1410,1411,11,.off,31458707,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 237032 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 237032 14477462747 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148751494879 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68063941724) (y := 80687553155) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235271992734 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86520497855) (y := 148751494879) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119480173130 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61617845397) (y := 57862327733) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 181203151312 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61722978182) (y := 119480173130) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 416475144046 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235271992734) (y := 181203151312) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 114526954424 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 57347743041) (y := 57179211383) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 171955259155 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 57428304731) (y := 114526954424) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 122511587424 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 59543302932) (y := 62968284492) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_237032 (atoms : Atoms) : Ideal.Paid params 98458 237032 81140266392 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 237032)
    (x := 66662803645) (y := 14477462747) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_237032 (atoms : Atoms) : Ideal.Paid params 20670 237032 203651853816 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 237032)
    (x := 122511587424) (y := 81140266392) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_237032 atoms)

private theorem M1996_237032 (atoms : Atoms) : Ideal.Paid params 1996 237032 375607112971 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 237032)
    (x := 171955259155) (y := 203651853816) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_237032 atoms)

private theorem M29_237032 (atoms : Atoms) : Ideal.Paid params 29 237032 792082257017 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 237032)
    (x := 416475144046) (y := 375607112971) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_237032 atoms)

private theorem budget : ticks 207832028468 ≤ params.sharpMainLo - ticks 792082257017 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 207832028468 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 792082257017) (amount := 207832028468)
    valid logRange (M29_237032 atoms) budget

end Ideal.G297
