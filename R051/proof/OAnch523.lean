import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G523 and Blocks.VerifiedGroups.V523. -/
namespace Ideal.G523

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨13248530072943984,13884459516445295,41,672183⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4338275966168794738,1447558996161553235,7174165434643053503078691⟩,
  ⟨1,5,8404825008768043534,2292918252450124349,6664237009141463915850059⟩,
  ⟨2,5,10817778851209060137,2593068280525617015,6541150837468666429277630⟩,
  ⟨2,6,19713225651419421508,4074109202287363656,6155407567315524306180109⟩,
  ⟨2,7,31792586413304043296,5977592291728146255,5845494170782230634631673⟩,
  ⟨2,8,47587824791241030444,8338812808910064246,5615906490178262595554205⟩,
  ⟨2,9,67636187083090000218,11183610769915278496,5450930486193352328011220⟩,
  ⟨2,10,91588513729709942181,14487523429360075810,5308256714566502514146120⟩,
  ⟨2,11,120154310118863535686,18282893108204927926,5198153774282660823061329⟩,
  ⟨3,11,195898080365529260675,25848040738200811635,5065473459263088734422129⟩,
  ⟨4,11,328870932444200196592,37524622175220608970,5026326725093768952992887⟩,
  ⟨5,11,535107334024542749864,53563154303826594758,5009841375270883115382370⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨21,22,11,.progression 8,12597507959,342385259⟩,
  ⟨22,24,11,.progression 8,12001372447,313432734⟩,
  ⟨24,25,12,.geometry,0,0⟩,
  ⟨25,27,11,.progression 7,10964645753,265719369⟩,
  ⟨27,28,12,.geometry,0,0⟩,
  ⟨28,29,12,.geometry,0,0⟩,
  ⟨29,31,11,.progression 7,9708679202,213159983⟩,
  ⟨31,32,12,.geometry,0,0⟩,
  ⟨32,33,12,.geometry,0,0⟩,
  ⟨33,35,11,.progression 6,8712633066,175096420⟩,
  ⟨35,66,11,.progression 6,8427224542,164937803⟩,
  ⟨66,67,12,.geometry,0,0⟩,
  ⟨67,70,10,.progression 5,7665824819,138804321⟩,
  ⟨70,72,10,.progression 5,7229121255,124813415⟩,
  ⟨72,75,10,.progression 5,7031122581,118773786⟩,
  ⟨75,76,12,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 78 41 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 41 78 86195254714 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨76,79,10,.progression 5,6494143704,103181971⟩,
  ⟨79,80,10,.progression 4,6180782145,94394696⟩,
  ⟨80,81,12,.geometry,0,0⟩,
  ⟨81,82,10,.progression 4,5761280585,83152130⟩,
  ⟨82,83,12,.geometry,0,0⟩,
  ⟨83,84,10,.progression 4,5285637326,71394629⟩,
  ⟨84,85,10,.progression 4,10056144181,130943299⟩,
  ⟨85,86,10,.progression 3,9498877607,118180345⟩,
  ⟨86,87,10,.progression 3,4539694061,54488828⟩,
  ⟨87,88,12,.geometry,0,0⟩,
  ⟨88,89,12,.geometry,0,0⟩,
  ⟨89,90,10,.progression 3,7958458633,86469448⟩,
  ⟨90,91,10,.progression 2,3747860736,38754471⟩,
  ⟨91,92,10,.progression 2,3693540156,37732432⟩,
  ⟨92,93,10,.progression 2,6851437634,65918033⟩,
  ⟨93,94,10,.progression 1,3274423781,30378958⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 159 78 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 78 159 74257269789 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨94,95,10,.progression 1,3155513448,28430199⟩,
  ⟨95,96,10,.progression 1,6054924800,52828491⟩,
  ⟨96,97,10,.progression 1,5721621077,47821765⟩,
  ⟨97,98,12,.geometry,0,0⟩,
  ⟨98,99,10,.progression 1,10578263507,83564525⟩,
  ⟨99,128,12,.geometry,0,0⟩,
  ⟨128,129,9,.progression 0,2445913864,18178977⟩,
  ⟨129,130,9,.progression 0,6847726762,48259641⟩,
  ⟨130,131,9,.progression 0,6524623874,44353224⟩,
  ⟨131,132,9,.progression 0,2060605594,13473532⟩,
  ⟨132,133,9,.progression 0,3981136728,25417266⟩,
  ⟨133,134,9,.progression 0,5705476240,35331734⟩,
  ⟨134,135,9,.progression 0,3674772404,22253836⟩,
  ⟨135,136,9,.progression 15,1769210513,10400124⟩,
  ⟨136,137,9,.progression 15,6655843885,37301504⟩,
  ⟨137,138,9,.progression 15,1570250392,8423041⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 337 159 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 159 337 67221920947 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨138,139,9,.progression 15,4532190506,23634878⟩,
  ⟨139,140,9,.progression 15,4343236931,21977308⟩,
  ⟨140,141,9,.progression 15,4134040605,20228932⟩,
  ⟨141,142,9,.progression 15,3957421354,18823042⟩,
  ⟨142,143,9,.progression 15,3766192341,17374376⟩,
  ⟨143,144,9,.progression 15,4796069733,21541783⟩,
  ⟨144,145,9,.progression 15,5705060902,24942618⟩,
  ⟨145,146,9,.progression 15,3243425673,13802150⟩,
  ⟨146,147,9,.progression 15,3131653219,13113767⟩,
  ⟨147,148,9,.progression 15,2990530619,12281135⟩,
  ⟨148,149,9,.progression 14,2848936907,11372058⟩,
  ⟨149,150,9,.progression 14,4561137462,17734090⟩,
  ⟨150,151,9,.progression 14,5215506905,19679470⟩,
  ⟨151,152,9,.progression 14,4128592628,15118898⟩,
  ⟨152,153,9,.progression 14,3966386759,14210639⟩,
  ⟨153,154,9,.progression 14,3025759899,10582541⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 723 337 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 337 723 64622560128 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨154,155,9,.progression 14,4325632664,14795986⟩,
  ⟨155,156,9,.progression 14,2774648891,9337554⟩,
  ⟨156,157,9,.progression 14,4607560044,15204654⟩,
  ⟨157,158,9,.progression 14,3155229586,10270602⟩,
  ⟨158,159,9,.progression 14,3639415215,11716051⟩,
  ⟨159,160,9,.progression 14,3470086405,11049435⟩,
  ⟨160,161,9,.progression 14,3867228200,12215669⟩,
  ⟨161,162,9,.progression 14,4748192338,14915321⟩,
  ⟨162,163,8,.progression 13,4022670247,12471397⟩,
  ⟨163,192,8,.progression 13,2890629872,8816686⟩,
  ⟨192,193,8,.progression 13,3675083308,11032877⟩,
  ⟨193,194,8,.progression 13,3517166324,10427959⟩,
  ⟨194,195,8,.progression 13,3812357042,11202603⟩,
  ⟨195,196,8,.progression 13,2411595979,7017953⟩,
  ⟨196,197,8,.progression 13,5362012984,15509035⟩,
  ⟨197,198,8,.progression 13,3292201257,9491805⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 1565 723 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 723 1565 59757185943 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨198,199,8,.progression 13,4553765136,13120508⟩,
  ⟨199,200,8,.progression 13,3335718290,9630702⟩,
  ⟨200,201,8,.progression 13,3201947085,9281521⟩,
  ⟨201,202,8,.progression 13,3365735991,9823406⟩,
  ⟨202,256,7,.progression 13,3223693843,9494225⟩,
  ⟨256,257,7,.progression 13,4204235968,12534587⟩,
  ⟨257,258,7,.progression 13,2959200087,8940623⟩,
  ⟨258,260,7,.progression 13,3844262215,11827726⟩,
  ⟨260,261,7,.progression 13,4166068143,13064609⟩,
  ⟨261,262,7,.progression 13,3049713907,9763260⟩,
  ⟨262,264,7,.progression 13,3138910148,10287444⟩,
  ⟨264,265,7,.progression 13,4944444737,16591845⟩,
  ⟨265,266,6,.progression 13,3079389784,10625658⟩,
  ⟨266,267,6,.progression 13,3534160786,12555006⟩,
  ⟨267,269,6,.progression 13,2814326024,10315901⟩,
  ⟨269,270,6,.progression 13,3782001778,14279188⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 3407 1565 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 1565 3407 57379710131 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨270,271,6,.progression 13,3781459016,14788638⟩,
  ⟨271,273,6,.progression 13,3629781682,14658557⟩,
  ⟨273,274,5,.progression 13,3781513965,15854461⟩,
  ⟨274,275,5,.progression 13,3464795985,15087683⟩,
  ⟨275,277,5,.progression 13,3462565490,15653520⟩,
  ⟨277,278,5,.progression 13,3446419268,16223535⟩,
  ⟨278,279,5,.progression 13,3430850639,16805616⟩,
  ⟨279,281,5,.progression 13,3780330220,19327001⟩,
  ⟨281,282,5,.progression 13,3142522104,16711995⟩,
  ⟨282,283,5,.progression 13,3699132949,20532888⟩,
  ⟨283,284,5,.progression 13,3436059350,19870783⟩,
  ⟨284,286,5,.progression 13,3511161392,21142723⟩,
  ⟨286,287,5,.progression 13,3867468188,24346878⟩,
  ⟨287,288,4,.progression 13,3306284805,21795867⟩,
  ⟨288,290,4,.progression 13,3725915908,25666255⟩,
  ⟨290,291,4,.progression 13,2944921202,21202474⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 7426 3407 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 3407 7426 56710851037 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨291,320,4,.progression 13,3930132090,29604956⟩,
  ⟨320,322,4,.progression 13,3268627248,25796799⟩,
  ⟨322,323,4,.progression 12,3292842506,27116716⟩,
  ⟨323,325,4,.progression 12,3904923311,33571941⟩,
  ⟨325,326,4,.progression 12,3804052392,34234402⟩,
  ⟨326,327,4,.progression 12,3578870117,33618817⟩,
  ⟨327,328,4,.progression 12,3367804505,33014505⟩,
  ⟨328,330,3,.geometry,3418806851,33344434⟩,
  ⟨330,331,3,.geometry,3451597359,31882918⟩,
  ⟨331,332,3,.geometry,3359821298,29383647⟩,
  ⟨332,334,3,.geometry,3829929295,31759681⟩,
  ⟨334,335,3,.geometry,3562813001,27992033⟩,
  ⟨335,336,3,.geometry,3463831827,25765365⟩,
  ⟨336,340,3,.geometry,3366378794,23687660⟩,
  ⟨340,341,3,.geometry,3837821500,25582020⟩,
  ⟨341,345,3,.geometry,3679866619,23206273⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 16198 7426 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 7426 16198 57587680880 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨345,349,2,.geometry,3311487078,19733671⟩,
  ⟨349,352,2,.geometry,3582716230,20265029⟩,
  ⟨352,384,2,.geometry,3628224818,19473331⟩,
  ⟨384,389,2,.geometry,3314829909,16819229⟩,
  ⟨389,394,2,.geometry,3648992212,17583250⟩,
  ⟨394,398,2,.geometry,3696469767,16842895⟩,
  ⟨398,402,2,.geometry,3706363299,15995330⟩,
  ⟨402,407,1,.geometry,3641902327,14876188⟩,
  ⟨407,411,1,.geometry,3370569388,13066205⟩,
  ⟨411,418,1,.geometry,3603710751,13220039⟩,
  ⟨418,452,1,.geometry,3428334323,11925702⟩,
  ⟨452,458,1,.geometry,3790425508,12472022⟩,
  ⟨458,463,1,.geometry,3427628749,10669554⟩,
  ⟨463,470,1,.geometry,3508331636,10336265⟩,
  ⟨470,475,1,.geometry,3950508583,10998150⟩,
  ⟨475,482,1,.geometry,3564358399,9381189⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 35347 16198 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 16198 35347 57408511026 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨482,516,1,.geometry,3635522877,9037371⟩,
  ⟨516,522,1,.geometry,3554746026,8355735⟩,
  ⟨522,528,0,.geometry,3590527461,7984796⟩,
  ⟨528,533,0,.geometry,3950538127,8315574⟩,
  ⟨533,540,0,.geometry,3472528012,6922581⟩,
  ⟨540,546,0,.geometry,3555607047,6715349⟩,
  ⟨546,581,0,.geometry,3725623821,6660296⟩,
  ⟨581,589,0,.geometry,3731834691,6313627⟩,
  ⟨589,596,0,.geometry,3654425653,5847927⟩,
  ⟨596,604,0,.geometry,3800241365,5750871⟩,
  ⟨604,611,0,.geometry,3747773830,5367397⟩,
  ⟨611,647,0,.geometry,3608125855,4880032⟩,
  ⟨647,654,0,.geometry,3687276375,4714149⟩,
  ⟨654,662,0,.geometry,3643465937,4402903⟩,
  ⟨662,674,0,.geometry,3885772391,4432232⟩,
  ⟨674,716,0,.geometry,3756898890,4043088⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 77146 35347 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 35347 77146 59100652286 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨716,728,0,.geometry,3867592927,3925311⟩,
  ⟨728,769,15,.geometry,3804686688,3655449⟩,
  ⟨769,782,15,.geometry,3755658263,3415193⟩,
  ⟨782,795,15,.geometry,3922279573,3376723⟩,
  ⟨795,837,15,.geometry,3807418017,3103435⟩,
  ⟨837,852,15,.geometry,3830352215,2953816⟩,
  ⟨852,866,15,.geometry,3845071995,2803482⟩,
  ⟨866,910,15,.geometry,3837630094,2645475⟩,
  ⟨910,924,15,.geometry,3833817692,2498066⟩,
  ⟨924,968,15,.geometry,3971130845,2445539⟩,
  ⟨968,981,15,.geometry,3907895877,2272431⟩,
  ⟨981,1024,15,.geometry,3978771176,2183977⟩,
  ⟨1024,1037,15,.geometry,3865792191,2003954⟩,
  ⟨1037,1051,15,.geometry,4079629954,1994240⟩,
  ⟨1051,1097,15,.geometry,3930425062,1812257⟩,
  ⟨1097,1155,15,.geometry,3926987546,1707332⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 168388 77146 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 77146 168388 62207936795 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨1155,1182,15,.geometry,4085805517,1672807⟩,
  ⟨1182,1238,15,.geometry,4074546732,1571330⟩,
  ⟨1238,1291,15,.geometry,4131380007,1500664⟩,
  ⟨1291,1345,15,.geometry,4090935548,1398063⟩,
  ⟨1345,1372,15,.geometry,4250197828,1365999⟩,
  ⟨1372,1377,15,.geometry,4191096165,1265418⟩,
  ⟨1377,1410,15,.geometry,4201831556,1193053⟩,
  ⟨1410,1412,15,.geometry,1247298594,339548⟩,
  ⟨1412,1415,15,.off,3096618751,0⟩,
  ⟨1415,1420,15,.off,4278271757,0⟩,
  ⟨1420,1425,15,.off,4439291739,0⟩,
  ⟨1425,1429,15,.off,4385070967,0⟩,
  ⟨1429,1433,14,.off,4408581822,0⟩,
  ⟨1433,1439,14,.off,4574656361,0⟩,
  ⟨1439,1443,14,.off,4611384296,0⟩,
  ⟨1443,1476,14,.off,4576308040,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 350057 168388 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 168388 350057 64653582562 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1476,1480,14,.off,4587736849,0⟩,
  ⟨1480,1485,14,.off,4563906311,0⟩,
  ⟨1485,1490,14,.off,4627967231,0⟩,
  ⟨1490,1495,14,.off,4749453191,0⟩,
  ⟨1495,1499,14,.off,4784754480,0⟩,
  ⟨1499,1539,14,.off,4729296373,0⟩,
  ⟨1539,1544,14,.off,4868129238,0⟩,
  ⟨1544,1549,14,.off,4917129522,0⟩,
  ⟨1549,1554,14,.off,4963114064,0⟩,
  ⟨1554,1600,14,.off,4975211316,0⟩,
  ⟨1600,1605,14,.off,5108405531,0⟩,
  ⟨1605,1610,14,.off,5118757437,0⟩,
  ⟨1610,1615,14,.off,5180234412,0⟩,
  ⟨1615,3520,14,.off,1964219132,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 672183 350057 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 350057 672183 65138315087 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M78_337 (atoms : Atoms) : Ideal.Paid params 78 337 141479190736 [] :=
  Ideal.Paid.append (o := params) (a := 78) (b := 159) (c := 337)
    (x := 74257269789) (y := 67221920947) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M41_337 (atoms : Atoms) : Ideal.Paid params 41 337 227674445450 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 78) (c := 337)
    (x := 86195254714) (y := 141479190736) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M78_337 atoms)

private theorem M723_3407 (atoms : Atoms) : Ideal.Paid params 723 3407 117136896074 [] :=
  Ideal.Paid.append (o := params) (a := 723) (b := 1565) (c := 3407)
    (x := 59757185943) (y := 57379710131) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M337_3407 (atoms : Atoms) : Ideal.Paid params 337 3407 181759456202 [] :=
  Ideal.Paid.append (o := params) (a := 337) (b := 723) (c := 3407)
    (x := 64622560128) (y := 117136896074) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M723_3407 atoms)

private theorem M41_3407 (atoms : Atoms) : Ideal.Paid params 41 3407 409433901652 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 337) (c := 3407)
    (x := 227674445450) (y := 181759456202) (xs := []) (ys := [])
    (by decide) (by decide) (M41_337 atoms) (M337_3407 atoms)

private theorem M7426_35347 (atoms : Atoms) : Ideal.Paid params 7426 35347 114996191906 [] :=
  Ideal.Paid.append (o := params) (a := 7426) (b := 16198) (c := 35347)
    (x := 57587680880) (y := 57408511026) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M3407_35347 (atoms : Atoms) : Ideal.Paid params 3407 35347 171707042943 [] :=
  Ideal.Paid.append (o := params) (a := 3407) (b := 7426) (c := 35347)
    (x := 56710851037) (y := 114996191906) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M7426_35347 atoms)

private theorem M35347_168388 (atoms : Atoms) : Ideal.Paid params 35347 168388 121308589081 [] :=
  Ideal.Paid.append (o := params) (a := 35347) (b := 77146) (c := 168388)
    (x := 59100652286) (y := 62207936795) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M168388_672183 (atoms : Atoms) : Ideal.Paid params 168388 672183 129791897649 [] :=
  Ideal.Paid.append (o := params) (a := 168388) (b := 350057) (c := 672183)
    (x := 64653582562) (y := 65138315087) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M35347_672183 (atoms : Atoms) : Ideal.Paid params 35347 672183 251100486730 [] :=
  Ideal.Paid.append (o := params) (a := 35347) (b := 168388) (c := 672183)
    (x := 121308589081) (y := 129791897649) (xs := []) (ys := [])
    (by decide) (by decide) (M35347_168388 atoms) (M168388_672183 atoms)

private theorem M3407_672183 (atoms : Atoms) : Ideal.Paid params 3407 672183 422807529673 [] :=
  Ideal.Paid.append (o := params) (a := 3407) (b := 35347) (c := 672183)
    (x := 171707042943) (y := 251100486730) (xs := []) (ys := [])
    (by decide) (by decide) (M3407_35347 atoms) (M35347_672183 atoms)

private theorem M41_672183 (atoms : Atoms) : Ideal.Paid params 41 672183 832241431325 [] :=
  Ideal.Paid.append (o := params) (a := 41) (b := 3407) (c := 672183)
    (x := 409433901652) (y := 422807529673) (xs := []) (ys := [])
    (by decide) (by decide) (M41_3407 atoms) (M3407_672183 atoms)

private theorem budget : ticks 167362479561 ≤ params.sharpMainLo - ticks 832241431325 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 167362479561 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 832241431325) (amount := 167362479561)
    valid logRange (M41_672183 atoms) budget

end Ideal.G523
