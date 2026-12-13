import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G517 and Blocks.VerifiedGroups.V517. -/
namespace Ideal.G517

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨10000000000000000,10480000000000000,41,672183⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4993454086432979244,1666173104939671063,7174165455233446581720220⟩,
  ⟨1,5,9674144276313007299,2639200705593415974,6664237028268324153117558⟩,
  ⟨2,5,12451508765745177883,2984680168297442258,6541150856242260118627260⟩,
  ⟨2,6,22690369722568527603,4689391725959635239,6155407584982005867679987⟩,
  ⟨2,7,36593987920444337463,6880343761588966479,5845494187559237495124058⟩,
  ⟨2,8,54774665625434839414,9598161916836837225,5615906506296335586634850⟩,
  ⟨2,9,77850785547453359021,12872588633939777935,5450930501837931809423190⟩,
  ⟨2,10,105420457205408691098,16675466740347716501,5308256729801597566104682⟩,
  ⟨2,11,138300337420208844220,21044022978099186393,5198153789201752175326661⟩,
  ⟨3,11,225483133068882422812,29751678796909410149,5065473473801377627510981⟩,
  ⟨4,11,378537897451869167478,43191687804893859158,5026326739519703781816774⟩,
  ⟨5,11,615920665242576445915,61652400595360134009,5009841389649503753310543⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12608518228,346224959⟩,
  ⟨22,24,11,.progression 7,12012424121,316860993⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 7,10975774075,268769133⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 6,9719910611,215692973⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,10,.progression 5,8721242924,177349463⟩,
  ⟨35,66,10,.progression 5,8434857156,166870058⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,10,.progression 5,7673138799,140574138⟩,
  ⟨70,72,10,.progression 5,7236469208,126598096⟩,
  ⟨72,75,10,.progression 5,7038487422,120565706⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 86300328063 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,10,.progression 4,6501555270,104543791⟩,
  ⟨79,80,10,.progression 4,6188222916,95667866⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 4,5768763119,84438253⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 3,5293170398,72639825⟩,
  ⟨84,85,10,.progression 3,10071269257,132772823⟩,
  ⟨85,86,10,.progression 3,9514069130,119922822⟩,
  ⟨86,87,10,.progression 3,4547316312,55365727⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 2,7973858177,87584742⟩,
  ⟨90,91,10,.progression 2,3755595338,39301791⟩,
  ⟨91,92,10,.progression 2,3701283764,38280941⟩,
  ⟨92,93,10,.progression 1,6867012407,66883669⟩,
  ⟨93,94,10,.progression 1,3282237690,30854958⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74392610986 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 1,3163349224,28908832⟩,
  ⟨95,96,10,.progression 1,6070645368,53791664⟩,
  ⟨96,97,9,.progression 1,5736663047,48792943⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,9,.progression 0,10601345772,84961427⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,9,.progression 0,2450952003,18477961⟩,
  ⟨129,130,9,.progression 0,6862924257,49165841⟩,
  ⟨130,131,9,.progression 0,6539879630,45265891⟩,
  ⟨131,132,9,.progression 0,2065712533,13780165⟩,
  ⟨132,133,9,.progression 0,3991378689,26033639⟩,
  ⟨133,134,9,.progression 15,5720894409,36091810⟩,
  ⟨134,135,9,.progression 15,3685079072,22618006⟩,
  ⟨135,136,9,.progression 15,1774379119,10573479⟩,
  ⟨136,137,9,.progression 15,6676617264,38001434⟩,
  ⟨137,138,9,.progression 15,1575467094,8599560⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 67400350133 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4547887605,24167517⟩,
  ⟨139,140,9,.progression 15,4358985820,22513348⟩,
  ⟨140,141,9,.progression 15,4149849460,20768914⟩,
  ⟨141,142,9,.progression 15,3973283391,19366518⟩,
  ⟨142,143,9,.progression 15,3782114670,17921818⟩,
  ⟨143,144,9,.progression 15,4817374243,22276619⟩,
  ⟨144,145,9,.progression 15,5731792385,25867801⟩,
  ⟨145,146,9,.progression 15,3259530312,14361589⟩,
  ⟨146,147,9,.progression 14,3147801026,13667694⟩,
  ⟨147,148,9,.progression 14,3006734971,12655982⟩,
  ⟨148,149,9,.progression 14,2865200873,11691401⟩,
  ⟨149,150,9,.progression 14,4588326610,18269587⟩,
  ⟨150,151,9,.progression 14,5248252823,20326767⟩,
  ⟨151,152,9,.progression 14,4155986652,15662494⟩,
  ⟨152,153,9,.progression 14,3993863586,14757505⟩,
  ⟨153,154,9,.progression 14,3047820057,11023146⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64960103184 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4358842517,15461623⟩,
  ⟨155,156,9,.progression 14,2796852972,9783848⟩,
  ⟨156,157,9,.progression 14,4646570120,15991720⟩,
  ⟨157,158,9,.progression 14,3183182149,10836281⟩,
  ⟨158,159,9,.progression 14,3673057872,12398803⟩,
  ⟨159,160,8,.progression 14,3500859242,11736945⟩,
  ⟨160,161,8,.progression 14,3898193460,13023120⟩,
  ⟨161,162,8,.progression 13,4781891999,15685326⟩,
  ⟨162,163,8,.progression 13,4052620100,13061668⟩,
  ⟨163,192,8,.progression 13,2913167546,9262197⟩,
  ⟨192,193,8,.progression 13,3705245443,11631068⟩,
  ⟨193,194,8,.progression 13,3547432082,11030015⟩,
  ⟨194,195,8,.progression 13,3846504941,11883607⟩,
  ⟨195,196,8,.progression 13,2434454676,7475444⟩,
  ⟨196,197,8,.progression 13,5415551018,16584019⟩,
  ⟨197,198,8,.progression 13,3326742096,10187478⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 60277201395 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4603826424,14131677⟩,
  ⟨199,200,7,.progression 13,3374277232,10414020⟩,
  ⟨200,201,7,.progression 13,3237583145,10069461⟩,
  ⟨201,202,7,.progression 13,3401513208,10695805⟩,
  ⟨202,256,7,.progression 13,3257128587,10371999⟩,
  ⟨256,257,7,.progression 13,4249987487,13739031⟩,
  ⟨257,258,7,.progression 13,2992858674,9828946⟩,
  ⟨258,260,7,.progression 13,3890334236,13047276⟩,
  ⟨260,261,7,.progression 13,4218465980,14455387⟩,
  ⟨261,262,7,.progression 13,3089919842,10833254⟩,
  ⟨262,264,6,.progression 13,3178531482,11446993⟩,
  ⟨264,265,6,.progression 13,5003613874,18507931⟩,
  ⟨265,266,6,.progression 13,3114882874,11883214⟩,
  ⟨266,267,6,.progression 13,3576900700,14073125⟩,
  ⟨267,269,6,.progression 13,2850069033,11588722⟩,
  ⟨269,270,6,.progression 13,3832202270,16070927⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 58073252816 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,5,.progression 13,3828580911,16677441⟩,
  ⟨271,273,5,.progression 13,3672119848,16557717⟩,
  ⟨273,274,5,.progression 13,3823710228,17938933⟩,
  ⟨274,275,5,.progression 13,3505375872,17096921⟩,
  ⟨275,277,5,.progression 13,3505052647,17761827⟩,
  ⟨277,278,5,.progression 13,3490834218,18432595⟩,
  ⟨278,279,5,.progression 13,3477200444,19116007⟩,
  ⟨279,281,5,.progression 13,3834004103,22008681⟩,
  ⟨281,282,5,.progression 13,3189191837,19048605⟩,
  ⟨282,283,5,.progression 13,3756774161,23425233⟩,
  ⟨283,284,4,.progression 13,3488202840,22687919⟩,
  ⟨284,286,4,.progression 13,3560400884,24157423⟩,
  ⟨286,287,4,.progression 13,3916638855,27838254⟩,
  ⟨287,288,4,.progression 13,3349593937,24937419⟩,
  ⟨288,290,4,.progression 13,3777039717,29381854⟩,
  ⟨290,291,4,.progression 13,2987240280,24284072⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 57503311683 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,4,.progression 13,3989324377,33923622⟩,
  ⟨320,322,4,.progression 12,3320279528,29501764⟩,
  ⟨322,323,4,.progression 12,3347254863,30982698⟩,
  ⟨323,325,4,.progression 12,3972520964,38384694⟩,
  ⟨325,326,3,.progression 12,3870862563,39168026⟩,
  ⟨326,327,3,.progression 12,3635882706,38485321⟩,
  ⟨327,328,3,.geometry,3415786423,34389433⟩,
  ⟨328,330,3,.geometry,3465707385,33092082⟩,
  ⟨330,331,3,.geometry,3501277010,31641627⟩,
  ⟨331,332,3,.geometry,3410549328,29161270⟩,
  ⟨332,334,3,.geometry,3890481884,31519321⟩,
  ⟨334,335,3,.geometry,3621810226,27780188⟩,
  ⟨335,336,3,.geometry,3523914131,25570371⟩,
  ⟨336,340,3,.geometry,3427554243,23508391⟩,
  ⟨340,341,2,.geometry,3902585507,25388414⟩,
  ⟨341,345,2,.geometry,3734194323,23030647⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 58525513330 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,2,.geometry,3353368260,19584325⟩,
  ⟨349,352,2,.geometry,3630199353,20111663⟩,
  ⟨352,384,2,.geometry,3678609381,19325956⟩,
  ⟨384,389,2,.geometry,3363199805,16691940⟩,
  ⟨389,394,1,.geometry,3703782937,17450179⟩,
  ⟨394,398,1,.geometry,3751328307,16715427⟩,
  ⟨398,402,1,.geometry,3760719701,15874277⟩,
  ⟨402,407,1,.geometry,3696557859,14763604⟩,
  ⟨407,411,1,.geometry,3423505218,12967320⟩,
  ⟨411,418,1,.geometry,3663059000,13119990⟩,
  ⟨418,452,1,.geometry,3487406203,11835448⟩,
  ⟨452,458,1,.geometry,3858865433,12377634⟩,
  ⟨458,463,1,.geometry,3492440597,10588807⟩,
  ⟨463,470,1,.geometry,3577736105,10258040⟩,
  ⟨470,475,1,.geometry,4032334907,10914916⟩,
  ⟨475,482,0,.geometry,3640598349,9310192⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 58345601133 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,0,.geometry,3704106463,8968976⟩,
  ⟨516,522,0,.geometry,3612746579,8292498⟩,
  ⟨522,528,0,.geometry,3644010669,7924368⟩,
  ⟨528,533,0,.geometry,4012268258,8252642⟩,
  ⟨533,540,0,.geometry,3529391361,6870191⟩,
  ⟨540,546,0,.geometry,3616575383,6664527⟩,
  ⟨546,581,0,.geometry,3792535689,6609891⟩,
  ⟨581,589,0,.geometry,3802007941,6265846⟩,
  ⟨589,596,0,.geometry,3726365040,5803671⟩,
  ⟨596,604,0,.geometry,3878526240,5707349⟩,
  ⟨604,611,0,.geometry,3828467706,5326777⟩,
  ⟨611,647,0,.geometry,3689412125,4843101⟩,
  ⟨647,654,0,.geometry,3774075542,4678473⟩,
  ⟨654,662,0,.geometry,3733032724,4369583⟩,
  ⟨662,674,15,.geometry,3977256450,4398689⟩,
  ⟨674,716,15,.geometry,3832226690,4012491⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 60251993933 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,15,.geometry,3931166003,3895606⟩,
  ⟨728,769,15,.geometry,3866329168,3627786⟩,
  ⟨769,782,15,.geometry,3819438606,3389348⟩,
  ⟨782,795,15,.geometry,3992046535,3351169⟩,
  ⟨795,837,15,.geometry,3878310207,3079950⟩,
  ⟨837,852,15,.geometry,3905013078,2931463⟩,
  ⟨852,866,15,.geometry,3923528486,2782266⟩,
  ⟨866,910,15,.geometry,3919552025,2625456⟩,
  ⟨910,924,15,.geometry,3919404975,2479163⟩,
  ⟨924,968,15,.geometry,4063791755,2427033⟩,
  ⟨968,981,15,.geometry,4003210889,2255235⟩,
  ⟨981,1024,15,.geometry,4080166142,2167450⟩,
  ⟨1024,1037,15,.geometry,3968619959,1988790⟩,
  ⟨1037,1051,15,.geometry,4192940769,1979149⟩,
  ⟨1051,1097,15,.geometry,4044310995,1798543⟩,
  ⟨1097,1155,15,.geometry,4045634696,1694413⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 63595937108 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,4214545966,1660149⟩,
  ⟨1182,1238,15,.geometry,4208311575,1559441⟩,
  ⟨1238,1291,15,.geometry,4272587671,1489310⟩,
  ⟨1291,1345,15,.geometry,4236502479,1387485⟩,
  ⟨1345,1372,15,.geometry,4407554929,1355664⟩,
  ⟨1372,1375,15,.geometry,1543945198,454140⟩,
  ⟨1375,1377,15,.off,2807692538,0⟩,
  ⟨1377,1410,15,.off,4369949202,0⟩,
  ⟨1410,1415,15,.off,4525361656,0⟩,
  ⟨1415,1420,14,.off,4454619480,0⟩,
  ⟨1420,1425,14,.off,4595890283,0⟩,
  ⟨1425,1429,14,.off,4513309967,0⟩,
  ⟨1429,1433,14,.off,4527932660,0⟩,
  ⟨1433,1439,14,.off,4703916278,0⟩,
  ⟨1439,1443,14,.off,4747304221,0⟩,
  ⟨1443,1476,14,.off,4717004404,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 66854334696 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,14,.off,4734743727,0⟩,
  ⟨1480,1485,14,.off,4716295043,0⟩,
  ⟨1485,1490,14,.off,4788799149,0⟩,
  ⟨1490,1495,14,.off,4921297974,0⟩,
  ⟨1495,1499,14,.off,4964839869,0⟩,
  ⟨1499,1539,14,.off,4914390523,0⟩,
  ⟨1539,1544,14,.off,5066062609,0⟩,
  ⟨1544,1549,14,.off,5124792663,0⟩,
  ⟨1549,1554,14,.off,5180676802,0⟩,
  ⟨1554,1600,14,.off,5201520229,0⟩,
  ⟨1600,1605,14,.off,5349304709,0⟩,
  ⟨1605,1610,14,.off,5368859440,0⟩,
  ⟨1610,1615,14,.off,5442410132,0⟩,
  ⟨1615,3520,14,.off,2066022436,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 672183 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 672183 67840015305 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 141792961119 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74392610986) (y := 67400350133) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 228093289182 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 86300328063) (y := 141792961119) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M723_3407 (atoms : Atoms) : Ideal.Paid params 723 3407 118350454211 [] :=
  Ideal.Paid.append (o := params) (a := 723) (b := 1565) (c := 3407)
    (x := 60277201395) (y := 58073252816) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M337_3407 (atoms : Atoms) : Ideal.Paid params 337 3407 183310557395 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 3407)
    (x := 64960103184) (y := 118350454211) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M723_3407 atoms)

private theorem M41_3407 (atoms : Atoms) : Ideal.Paid params 41 3407 411403846577 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 3407)
    (x := 228093289182) (y := 183310557395) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_3407 atoms)

private theorem M7426_35347 (atoms : Atoms) : Ideal.Paid params 7426 35347 116871114463 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 35347)
    (x := 58525513330) (y := 58345601133) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M3407_35347 (atoms : Atoms) : Ideal.Paid params 3407 35347 174374426146 [] :=
  Ideal.Paid.append (o := params) (a := 3407) (b := 7426) (c := 35347)
    (x := 57503311683) (y := 116871114463) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M7426_35347 atoms)

private theorem M35347_168388 (atoms : Atoms) : Ideal.Paid params 35347 168388 123847931041 [] :=
  Ideal.Paid.append (o := params) (a := 35347) (b := 77146) (c := 168388)
    (x := 60251993933) (y := 63595937108) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M168388_672183 (atoms : Atoms) : Ideal.Paid params 168388 672183 134694350001 [] :=
  Ideal.Paid.append (o := params) (a := 168388) (b := 350057) (c := 672183)
    (x := 66854334696) (y := 67840015305) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M35347_672183 (atoms : Atoms) : Ideal.Paid params 35347 672183 258542281042 [] :=
  Ideal.Paid.append (o := params) (a := 35347) (b := 168388) (c := 672183)
    (x := 123847931041) (y := 134694350001) (xs := []) (ys := [])
    (by decide) (by decide) (M35347_168388 atoms) (M168388_672183 atoms)

private theorem M3407_672183 (atoms : Atoms) : Ideal.Paid params 3407 672183 432916707188 [] :=
  Ideal.Paid.append (o := params) (a := 3407) (b := 35347) (c := 672183)
    (x := 174374426146) (y := 258542281042) (xs := []) (ys := [])
    (by decide) (by decide) (M3407_35347 atoms) (M35347_672183 atoms)

private theorem M41_672183 (atoms : Atoms) : Ideal.Paid params 41 672183 844320553765 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 3407) (c := 672183)
    (x := 411403846577) (y := 432916707188) (xs := []) (ys := [])
    (by decide) (by decide) (M41_3407 atoms) (M3407_672183 atoms)

private theorem budget : ticks 155223560575 ≤ params.sharpMainLo - ticks 844320553765 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 155223560575 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 844320553765) (amount := 155223560575)
    valid logRange (M41_672183 atoms) budget

end Ideal.G517
