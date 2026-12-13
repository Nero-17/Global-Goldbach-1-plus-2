import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G394 and Blocks.VerifiedGroups.V394. -/
namespace Ideal.G394

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨4828800000000000,4857772800000000,29,378477⟩
def heads : Array DesignQuote := #[
  ⟨1,4,6512228084980751790,2172943999423074403,6501587506248252364240612⟩,
  ⟨1,5,12616564022221461696,3441920482025788457,6039464864872763838350961⟩,
  ⟨2,5,16238671626413135393,3892478424163381312,5927918020402818332101735⟩,
  ⟨2,6,29591712017667555752,6115682447195158714,5578338177465756968767106⟩,
  ⟨2,7,47724156604933396658,8973018257460146314,5297479158353929890532448⟩,
  ⟨2,8,71434541339735209812,12517467891451077448,5089415320211125691376018⟩,
  ⟨3,8,107776369106744185256,16322949919709774906,5021796081835878692796096⟩,
  ⟨4,8,159487148409997148159,21054283584245362324,5005687280906270085122794⟩,
  ⟨5,8,216379723328669582370,25637958851460732674,5000933864238516725481491⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17890440795,640021970⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16699928094,561779428⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13922121428,398146047⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12533256222,326655110⟩,
  ⟨22,24,8,.progression 5,11938037418,298254131⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10902890320,252081195⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86363612158 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9648802208,201654673⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8654211842,165990246⟩,
  ⟨35,66,8,.progression 5,8369210301,156519749⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7610785466,132141435⟩,
  ⟨70,72,7,.progression 4,7175777311,118956893⟩,
  ⟨72,75,7,.progression 4,6978543047,113266080⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 4,6443634618,98576208⟩,
  ⟨79,80,7,.progression 3,6131475718,90367094⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5713576496,79644247⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67883133632 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5239740845,68431306⟩,
  ⟨84,85,7,.progression 3,9966296810,125566459⟩,
  ⟨85,86,7,.progression 2,9411127207,113205568⟩,
  ⟨86,87,7,.progression 2,4496603861,52171209⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7876434673,82420018⟩,
  ⟨90,91,7,.progression 1,3707698535,37072196⟩,
  ⟨91,92,7,.progression 1,3653575081,36131726⟩,
  ⟨92,93,7,.progression 1,6773454880,63480979⟩,
  ⟨93,94,7,.progression 0,3235977300,29404245⟩,
  ⟨94,95,7,.progression 0,3117492285,27502562⟩,
  ⟨95,96,7,.progression 0,5979792971,51070529⟩,
  ⟨96,97,7,.progression 0,5647667662,46184519⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10433372555,80580687⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80352456668 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 0,2411224887,17652358⟩,
  ⟨129,130,6,.progression 12,6747687037,47208268⟩,
  ⟨130,131,6,.progression 12,6427231292,43298804⟩,
  ⟨131,132,6,.progression 12,2029075012,13120857⟩,
  ⟨132,133,6,.progression 12,3919216445,24710293⟩,
  ⟨133,134,6,.progression 12,5614759783,34267967⟩,
  ⟨134,135,6,.progression 12,3615339570,21542944⟩,
  ⟨135,136,6,.progression 12,1740045553,10107936⟩,
  ⟨136,137,6,.progression 12,6542578317,36561428⟩,
  ⟨137,138,6,.progression 12,1542686366,8328667⟩,
  ⟨138,139,6,.progression 12,4450926096,23517106⟩,
  ⟨139,140,6,.progression 12,4263478371,22028328⟩,
  ⟨140,141,6,.progression 12,4055942954,20459391⟩,
  ⟨141,142,6,.progression 12,3880719883,19199066⟩,
  ⟨142,143,6,.progression 12,3690996080,17901833⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61291812892 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4697574515,22217953⟩,
  ⟨144,145,6,.progression 11,5584202334,25605969⟩,
  ⟨145,146,6,.progression 11,3172302561,14093005⟩,
  ⟨146,147,6,.progression 11,3061391002,13340880⟩,
  ⟨147,148,6,.progression 11,2921350496,12430789⟩,
  ⟨148,149,6,.progression 11,2780835627,11563780⟩,
  ⟨149,150,6,.progression 11,4449051845,18180772⟩,
  ⟨150,151,6,.progression 11,5082944129,20384140⟩,
  ⟨151,152,6,.progression 11,4019748445,15842656⟩,
  ⟨152,153,6,.progression 11,3858743887,15032429⟩,
  ⟨153,154,6,.progression 11,2940728599,11325914⟩,
  ⟨154,155,6,.progression 11,4199637343,16030724⟩,
  ⟨155,156,6,.progression 11,2691439850,10220055⟩,
  ⟨156,157,6,.progression 11,4463718832,16879374⟩,
  ⟨157,158,6,.progression 10,3053447306,11426207⟩,
  ⟨158,159,6,.progression 10,3518305488,12970557⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60742967463 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 10,3350150252,12158523⟩,
  ⟨160,161,6,.progression 10,3728542617,13361548⟩,
  ⟨161,162,6,.progression 10,4571394772,16214341⟩,
  ⟨162,163,5,.progression 10,3871468797,13627207⟩,
  ⟨163,192,5,.progression 10,2779725565,9744934⟩,
  ⟨192,193,5,.progression 10,3530739058,12354743⟩,
  ⟨193,194,5,.progression 10,3375923469,11821765⟩,
  ⟨194,195,5,.progression 10,3656287784,12834747⟩,
  ⟨195,196,5,.progression 10,2310086569,8162019⟩,
  ⟨196,197,5,.progression 10,5130310059,18289292⟩,
  ⟨197,198,5,.progression 10,3146246903,11342117⟩,
  ⟨198,199,5,.progression 10,4346830744,15873326⟩,
  ⟨199,200,5,.progression 10,3179748170,11813216⟩,
  ⟨200,201,5,.progression 10,3048533880,11514977⟩,
  ⟨201,202,5,.progression 10,3199957515,12338734⟩,
  ⟨202,256,5,.progression 10,3061344451,12061585⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 56490803679 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3990654429,16103624⟩,
  ⟨257,258,5,.progression 10,2807614428,11601435⟩,
  ⟨258,260,5,.progression 10,3645320076,15522534⟩,
  ⟨260,261,5,.progression 10,3948350126,17317903⟩,
  ⟨261,262,5,.progression 10,2888748761,13062528⟩,
  ⟨262,264,5,.progression 10,2971460847,13890314⟩,
  ⟨264,265,5,.progression 10,4677955456,22583583⟩,
  ⟨265,266,5,.progression 10,2912373700,14582856⟩,
  ⟨266,267,5,.progression 10,3344608507,17357655⟩,
  ⟨267,269,5,.progression 10,2665196554,14362269⟩,
  ⟨269,270,5,.progression 10,3583899944,19997951⟩,
  ⟨270,271,5,.progression 10,3586140211,20841964⟩,
  ⟨271,273,5,.progression 10,3444730715,20764869⟩,
  ⟨273,274,5,.progression 10,3593202857,22578581⟩,
  ⟨274,275,4,.progression 10,3295999450,21587351⟩,
  ⟨275,277,4,.progression 10,3295223707,22490363⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 54936125548 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3281339313,23403791⟩,
  ⟨278,279,4,.progression 10,3268005970,24330432⟩,
  ⟨279,281,4,.progression 10,3602714733,28077900⟩,
  ⟨281,282,4,.progression 10,2996307173,24348860⟩,
  ⟨282,283,4,.progression 10,3528912296,30000516⟩,
  ⟨283,284,4,.progression 10,3279682886,29104242⟩,
  ⟨284,286,4,.progression 10,3353176917,31035118⟩,
  ⟨286,287,4,.progression 10,3695721774,35816451⟩,
  ⟨287,288,3,.progression 9,3164929067,32068847⟩,
  ⟨288,290,3,.progression 9,3567180898,37731138⟩,
  ⟨290,291,3,.progression 9,2819923301,31145136⟩,
  ⟨291,320,3,.progression 9,3763978522,43457405⟩,
  ⟨320,322,3,.progression 9,3131032418,37843149⟩,
  ⟨322,323,3,.geometry,3154811364,37262611⟩,
  ⟨323,325,3,.geometry,3741990052,41832462⟩,
  ⟨325,326,3,.geometry,3646140750,38447898⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 54521753390 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3431052563,34246927⟩,
  ⟨327,328,3,.geometry,3229431129,30515821⟩,
  ⟨328,330,2,.geometry,3276071228,29364603⟩,
  ⟨330,331,2,.geometry,3306730866,28077526⟩,
  ⟨331,332,2,.geometry,3218034139,25876556⟩,
  ⟨332,334,2,.geometry,3667416792,27968998⟩,
  ⟨334,335,2,.geometry,3410770155,24651039⟩,
  ⟨335,336,2,.geometry,3315132747,22690135⟩,
  ⟨336,340,1,.geometry,3219883343,20860415⟩,
  ⟨340,341,1,.geometry,3666573975,22528673⟩,
  ⟨341,345,1,.geometry,3511372226,20436484⟩,
  ⟨345,349,1,.geometry,3156139712,17378355⟩,
  ⟨349,352,1,.geometry,3419811597,17846294⟩,
  ⟨352,384,1,.geometry,3468721202,17149089⟩,
  ⟨384,389,1,.geometry,3174669586,14811767⟩,
  ⟨389,394,1,.geometry,3500549123,15484599⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 54342247664 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3552757480,14832609⟩,
  ⟨398,402,1,.geometry,3568995848,14086206⟩,
  ⟨402,407,1,.geometry,3515755310,13100639⟩,
  ⟨407,411,0,.geometry,3262394314,11506687⟩,
  ⟨411,418,0,.geometry,3486771506,11642161⟩,
  ⟨418,452,0,.geometry,3315871741,10502309⟩,
  ⟨452,458,0,.geometry,3664633503,10983424⟩,
  ⟨458,463,0,.geometry,3312524212,9396089⟩,
  ⟨463,470,0,.geometry,3389100920,9102580⟩,
  ⟨470,475,0,.geometry,3814557634,9685466⟩,
  ⟨475,482,0,.geometry,3440135749,8261498⟩,
  ⟨482,516,0,.geometry,3507153960,7958716⟩,
  ⟨516,522,0,.geometry,3427588111,7358437⟩,
  ⟨522,528,0,.geometry,3464579198,7031772⟩,
  ⟨528,533,0,.geometry,3823322463,7323070⟩,
  ⟨533,540,0,.geometry,3370956152,6096338⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 56075966102 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3462415558,5913840⟩,
  ⟨546,581,0,.geometry,3639904095,5865358⟩,
  ⟨581,589,12,.geometry,3650458402,5560066⟩,
  ⟨589,596,12,.geometry,3571178112,5149951⟩,
  ⟨596,604,12,.geometry,3709837813,5064479⟩,
  ⟨604,611,12,.geometry,3654772437,4726775⟩,
  ⟨611,647,12,.geometry,3514628225,4297579⟩,
  ⟨647,654,12,.geometry,3587627462,4151495⟩,
  ⟨654,662,12,.geometry,3540829805,3877399⟩,
  ⟨662,674,12,.geometry,3771625953,3903227⟩,
  ⟨674,716,12,.geometry,3641853690,3560530⟩,
  ⟨716,728,12,.geometry,3744173908,3456811⟩,
  ⟨728,769,12,.geometry,3690799349,3219158⟩,
  ⟨769,782,12,.geometry,3654788117,3007578⟩,
  ⟨782,795,12,.geometry,3829369224,2973700⟩,
  ⟨795,837,12,.geometry,3729708070,2733031⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 58461431197 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3765336522,2601270⟩,
  ⟨852,866,12,.geometry,3793626827,2468879⟩,
  ⟨866,910,12,.geometry,3800532540,2329732⟩,
  ⟨910,924,12,.geometry,3811514915,2199917⟩,
  ⟨924,968,12,.geometry,3963817095,2153660⟩,
  ⟨968,981,12,.geometry,3916964582,2001213⟩,
  ⟨981,1024,12,.geometry,4005143500,1923317⟩,
  ⟨1024,1037,12,.geometry,3908399923,1764781⟩,
  ⟨1037,1051,12,.geometry,4143481812,1756227⟩,
  ⟨1051,1097,12,.geometry,4010530195,1595965⟩,
  ⟨1097,1155,12,.geometry,4026168788,1503563⟩,
  ⟨1155,1159,12,.geometry,466487898,167818⟩,
  ⟨1159,1182,12,.off,3742999733,0⟩,
  ⟨1182,1238,11,.off,4210899611,0⟩,
  ⟨1238,1291,11,.off,4260651418,0⟩,
  ⟨1291,1345,11,.off,4209701943,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 60058723644 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4363744090,0⟩,
  ⟨1372,1377,11,.off,4293012006,0⟩,
  ⟨1377,1410,11,.off,4293938167,0⟩,
  ⟨1410,1415,11,.off,4428994068,0⟩,
  ⟨1415,1420,11,.off,4350480273,0⟩,
  ⟨1420,1425,11,.off,4502657217,0⟩,
  ⟨1425,1429,11,.off,4436083217,0⟩,
  ⟨1429,1433,11,.off,4465385336,0⟩,
  ⟨1433,1439,11,.off,4654921009,0⟩,
  ⟨1439,1443,11,.off,4714438641,0⟩,
  ⟨1443,1476,11,.off,4701464580,0⟩,
  ⟨1476,1480,11,.off,4736678271,0⟩,
  ⟨1480,1483,11,.off,2802394266,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 378477 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 378477 56744191141 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148235590300 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67883133632) (y := 80352456668) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234599202458 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86363612158) (y := 148235590300) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 117233771142 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 60742967463) (y := 56490803679) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 178525584034 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61291812892) (y := 117233771142) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 413124786492 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234599202458) (y := 178525584034) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 108864001054 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 54521753390) (y := 54342247664) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 163800126602 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 54936125548) (y := 108864001054) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 114537397299 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 56075966102) (y := 58461431197) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_378477 (atoms : Atoms) : Ideal.Paid params 98458 378477 116802914785 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 378477)
    (x := 60058723644) (y := 56744191141) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_378477 (atoms : Atoms) : Ideal.Paid params 20670 378477 231340312084 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 378477)
    (x := 114537397299) (y := 116802914785) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_378477 atoms)

private theorem M1996_378477 (atoms : Atoms) : Ideal.Paid params 1996 378477 395140438686 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 378477)
    (x := 163800126602) (y := 231340312084) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_378477 atoms)

private theorem M29_378477 (atoms : Atoms) : Ideal.Paid params 29 378477 808265225178 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 378477)
    (x := 413124786492) (y := 395140438686) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_378477 atoms)

private theorem budget : ticks 191679480631 ≤ params.sharpMainLo - ticks 808265225178 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 191679480631 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 808265225178) (amount := 191679480631)
    valid logRange (M29_378477 atoms) budget

end Ideal.G394
