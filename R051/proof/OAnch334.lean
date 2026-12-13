import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G334 and Blocks.VerifiedGroups.V334. -/
namespace Ideal.G334

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3081429160000000,3118406309920000,29,309596⟩
def heads : Array DesignQuote := #[
  ⟨1,4,8152169838552827753,2720144941542137468,6501587557786930902548685⟩,
  ⟨1,5,15793729914491421645,4308681029450603574,6039464912748153951142038⟩,
  ⟨2,5,20327974104105840308,4872700584258553338,5927918067393966411147330⟩,
  ⟨2,6,37043642948861549175,7655762264113919378,5578338221685753674199630⟩,
  ⟨2,7,59742289467791952962,11232645769921296993,5297479200347531475284384⟩,
  ⟨2,8,89423541039930859155,15669675322919969687,5089415360555386209937112⟩,
  ⟨3,8,134917143887554731109,20433471671121195938,5021796121644115326993892⟩,
  ⟨4,8,199649981061809448934,26356271953940963761,5005687320586810781682156⟩,
  ⟨5,8,270869517688886603699,32094229809779894576,5000933903881376653557381⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17897986290,645454888⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16707520379,566773846⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13929837066,402189805⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12541043137,330766128⟩,
  ⟨22,24,8,.progression 5,11945857183,302396195⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10910771254,256281151⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86436877322 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 5,9656550215,205932658⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8661022337,169862418⟩,
  ⟨35,66,7,.progression 4,8375752404,159992302⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7616997859,135229276⟩,
  ⟨70,72,7,.progression 4,7182021485,122071407⟩,
  ⟨72,75,7,.progression 4,6984803021,116393582⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6449938303,100924447⟩,
  ⟨79,80,7,.progression 3,6137806725,92465185⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 3,5719946575,81764435⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67969474634 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5246158203,70127486⟩,
  ⟨84,85,7,.progression 2,9979186659,128217661⟩,
  ⟨85,86,7,.progression 1,9424079219,115825042⟩,
  ⟨86,87,7,.progression 1,4503104649,53400711⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7889581297,84733938⟩,
  ⟨90,91,7,.progression 1,3714304432,38239708⟩,
  ⟨91,92,7,.progression 1,3660189404,37301871⟩,
  ⟨92,93,7,.progression 0,6786765439,65284480⟩,
  ⟨93,94,7,.progression 0,3242657392,30119843⟩,
  ⟨94,95,7,.progression 0,3124192835,28222320⟩,
  ⟨95,96,7,.progression 0,5993239929,52519379⟩,
  ⟨96,97,6,.progression 0,5660114628,47646018⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 0,10455469981,83539148⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80514221672 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2416128825,18242371⟩,
  ⟨129,130,6,.progression 12,6762486332,48459452⟩,
  ⟨130,131,6,.progression 12,6442091933,44559549⟩,
  ⟨131,132,6,.progression 12,2034051395,13544668⟩,
  ⟨132,133,6,.progression 12,3929198781,25562508⟩,
  ⟨133,134,6,.progression 12,5629791441,35555354⟩,
  ⟨134,135,6,.progression 12,3625390042,22405768⟩,
  ⟨135,136,6,.progression 12,1745086869,10541852⟩,
  ⟨136,137,6,.progression 12,6562847781,38313387⟩,
  ⟨137,138,6,.progression 12,1547778326,8770501⟩,
  ⟨138,139,6,.progression 12,4466251460,24850325⟩,
  ⟨139,140,6,.progression 12,4278858269,23370058⟩,
  ⟨140,141,6,.progression 12,4071385996,21810990⟩,
  ⟨141,142,6,.progression 11,3896218924,20332586⟩,
  ⟨142,143,6,.progression 11,3706558608,18758211⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61489202562 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4718403249,23246093⟩,
  ⟨144,145,6,.progression 11,5610344442,26901109⟩,
  ⟨145,146,6,.progression 11,3188057058,14876592⟩,
  ⟨146,147,6,.progression 11,3077190955,14128725⟩,
  ⟨147,148,6,.progression 11,2937209990,13224223⟩,
  ⟨148,149,6,.progression 11,2796757894,12363110⟩,
  ⟨149,150,6,.progression 11,4475675867,19521144⟩,
  ⟨150,151,6,.progression 11,5115018199,22004353⟩,
  ⟨151,152,6,.progression 11,4046588198,17203300⟩,
  ⟨152,153,6,.progression 11,3885670831,16401260⟩,
  ⟨153,154,6,.progression 11,2962353021,12428767⟩,
  ⟨154,155,6,.progression 11,4232199930,17696843⟩,
  ⟨155,156,6,.progression 10,2713215821,11207307⟩,
  ⟨156,157,6,.progression 10,4501987819,18241820⟩,
  ⟨157,158,6,.progression 10,3080875195,12318144⟩,
  ⟨158,159,5,.progression 10,3550243366,14047453⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61157602078 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3379797006,13243358⟩,
  ⟨160,161,5,.progression 10,3760676954,14636126⟩,
  ⟨161,162,5,.progression 10,4609675792,17864686⟩,
  ⟨162,163,5,.progression 10,3903478931,15104681⟩,
  ⟨163,192,5,.progression 10,2803819111,10860069⟩,
  ⟨192,193,5,.progression 10,3562991539,13852041⟩,
  ⟨193,194,5,.progression 10,3408294248,13328740⟩,
  ⟨194,195,5,.progression 10,3692817842,14539329⟩,
  ⟨195,196,5,.progression 10,2334546605,9307139⟩,
  ⟨196,197,5,.progression 10,5187613029,20980027⟩,
  ⟨197,198,5,.progression 10,3183225554,13083418⟩,
  ⟨198,199,5,.progression 10,4400437247,18404326⟩,
  ⟨199,200,5,.progression 10,3221151980,13773896⟩,
  ⟨200,201,5,.progression 10,3090079050,13487228⟩,
  ⟨201,202,5,.progression 10,3245830390,14522389⟩,
  ⟨202,256,5,.progression 10,3107381660,14258694⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57123063085 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4053661062,19118401⟩,
  ⟨257,258,5,.progression 10,2853974131,13824949⟩,
  ⟨258,260,5,.progression 10,3708788462,18575124⟩,
  ⟨260,261,5,.progression 10,4020544440,20799083⟩,
  ⟨261,262,5,.progression 10,2944153556,15740772⟩,
  ⟨262,264,5,.progression 10,3031349019,16792717⟩,
  ⟨264,265,5,.progression 10,4776682780,27379632⟩,
  ⟨265,266,5,.progression 10,2977003513,17730574⟩,
  ⟨266,267,5,.progression 10,3422440886,21157575⟩,
  ⟨267,269,5,.progression 10,2730292803,17548198⟩,
  ⟨269,270,4,.progression 10,3669148278,24482756⟩,
  ⟨270,271,4,.progression 10,3668358165,25569724⟩,
  ⟨271,273,4,.progression 10,3520987281,25518551⟩,
  ⟨273,274,4,.progression 10,3669438784,27796109⟩,
  ⟨274,275,4,.progression 10,3366793920,26616565⟩,
  ⟨275,277,4,.progression 10,3369352649,27767552⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 56129388011 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3358839552,28933168⟩,
  ⟨278,279,4,.progression 10,3348890175,30113445⟩,
  ⟨279,281,4,.progression 10,3696389565,34790268⟩,
  ⟨281,282,4,.progression 10,3077765419,30197500⟩,
  ⟨282,283,3,.progression 10,3624409054,37240186⟩,
  ⟨283,284,3,.progression 10,3364564900,36155659⟩,
  ⟨284,286,3,.progression 9,3435938849,38486393⟩,
  ⟨286,287,3,.progression 9,3781902620,44327736⟩,
  ⟨287,288,3,.progression 9,3236300545,39690883⟩,
  ⟨288,290,3,.progression 9,3651440584,46747434⟩,
  ⟨290,291,3,.progression 9,2889679682,38624204⟩,
  ⟨291,320,3,.geometry,3861559394,48917431⟩,
  ⟨320,322,3,.geometry,3216193666,38488858⟩,
  ⟨322,323,2,.geometry,3244126522,36805323⟩,
  ⟨323,325,2,.geometry,3841881070,41319093⟩,
  ⟨325,326,2,.geometry,3736990427,37976064⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 55975685669 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3510611255,33826649⟩,
  ⟨327,328,2,.geometry,3298561490,30141330⟩,
  ⟨328,330,2,.geometry,3347259894,29004240⟩,
  ⟨330,331,2,.geometry,3382150916,27732959⟩,
  ⟨331,332,1,.geometry,3292886474,25558999⟩,
  ⟨332,334,1,.geometry,3753550483,27625762⟩,
  ⟨334,335,1,.geometry,3491689508,24348521⟩,
  ⟨335,336,1,.geometry,3394616296,22411682⟩,
  ⟨336,340,1,.geometry,3299046520,20604417⟩,
  ⟨340,341,1,.geometry,3760992161,22252202⟩,
  ⟨341,345,1,.geometry,3606136977,20185688⟩,
  ⟨345,349,1,.geometry,3245457264,17165089⟩,
  ⟨349,352,1,.geometry,3521089216,17627285⟩,
  ⟨352,384,1,.geometry,3576201226,16938636⟩,
  ⟨384,389,1,.geometry,3277866033,14629998⟩,
  ⟨389,394,0,.geometry,3614949966,15294573⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 55738413709 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3661506130,14650585⟩,
  ⟨398,402,0,.geometry,3670828577,13913341⟩,
  ⟨402,407,0,.geometry,3608366174,12939869⟩,
  ⟨407,411,0,.geometry,3341983343,11365478⟩,
  ⟨411,418,0,.geometry,3576017926,11499289⟩,
  ⟨418,452,0,.geometry,3404718025,10373426⟩,
  ⟨452,458,0,.geometry,3767588193,10848637⟩,
  ⟨458,463,0,.geometry,3410038440,9280782⟩,
  ⟨463,470,0,.geometry,3493543210,8990875⟩,
  ⟨470,475,0,.geometry,3937714493,9566608⟩,
  ⟨475,482,0,.geometry,3556384094,8160114⟩,
  ⟨482,516,0,.geometry,3631213614,7861049⟩,
  ⟨516,522,0,.geometry,3554312932,7268136⟩,
  ⟨522,528,0,.geometry,3598450098,6945481⟩,
  ⟨528,533,12,.geometry,3963457965,7233204⟩,
  ⟨533,540,12,.geometry,3484605357,6021526⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 57817646971 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3568738113,5841268⟩,
  ⟨546,581,12,.geometry,3740231708,5793382⟩,
  ⟨581,589,12,.geometry,3747355301,5491836⟩,
  ⟨589,596,12,.geometry,3670538439,5086754⟩,
  ⟨596,604,12,.geometry,3817988965,5002331⟩,
  ⟨604,611,12,.geometry,3766278393,4668771⟩,
  ⟨611,647,12,.geometry,3626980398,4244843⟩,
  ⟨647,654,12,.geometry,3707628080,4100552⟩,
  ⟨654,662,12,.geometry,3664685881,3829819⟩,
  ⟨662,674,12,.geometry,3909659012,3855331⟩,
  ⟨674,716,12,.geometry,3781257656,3516840⟩,
  ⟨716,728,12,.geometry,3894024173,3414394⟩,
  ⟨728,769,12,.geometry,3845093273,3179658⟩,
  ⟨769,782,12,.geometry,3814433209,2970674⟩,
  ⟨782,795,12,.geometry,4003999095,2937212⟩,
  ⟨795,837,12,.geometry,3907154437,2699497⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 60532679295 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3952216050,2569353⟩,
  ⟨852,866,12,.geometry,3990006984,2438587⟩,
  ⟨866,910,12,.geometry,4005586850,2301148⟩,
  ⟨910,924,12,.geometry,4025743766,2172927⟩,
  ⟨924,968,12,.geometry,4195751556,2127237⟩,
  ⟨968,981,12,.geometry,4155542381,1976662⟩,
  ⟨981,1024,12,.geometry,4258939699,1899722⟩,
  ⟨1024,1037,12,.geometry,4165782490,1743132⟩,
  ⟨1037,1039,11,.geometry,429372066,173361⟩,
  ⟨1039,1051,11,.off,3978072379,0⟩,
  ⟨1051,1097,11,.off,4245591083,0⟩,
  ⟨1097,1155,11,.off,4240862432,0⟩,
  ⟨1155,1182,11,.off,4411278501,0⟩,
  ⟨1182,1238,11,.off,4398020106,0⟩,
  ⟨1238,1291,11,.off,4458232887,0⟩,
  ⟨1291,1345,11,.off,4413434119,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 63341835478 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4584032321,0⟩,
  ⟨1372,1377,11,.off,4519054952,0⟩,
  ⟨1377,1410,11,.off,4529405915,0⟩,
  ⟨1410,1415,11,.off,4682093811,0⟩,
  ⟨1415,1420,11,.off,4609219156,0⟩,
  ⟨1420,1425,11,.off,4781329075,0⟩,
  ⟨1425,1429,11,.off,4721576293,0⟩,
  ⟨1429,1433,11,.off,4764125889,0⟩,
  ⟨1433,1435,11,.off,2428883996,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 309596 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 309596 39619721408 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148483696306 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67969474634) (y := 80514221672) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234920573628 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86436877322) (y := 148483696306) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 118280665163 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61157602078) (y := 57123063085) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 179769867725 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61489202562) (y := 118280665163) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 414690441353 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 234920573628) (y := 179769867725) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 111714099378 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 55975685669) (y := 55738413709) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 167843487389 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 56129388011) (y := 111714099378) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 118350326266 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 57817646971) (y := 60532679295) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_309596 (atoms : Atoms) : Ideal.Paid params 98458 309596 102961556886 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 309596)
    (x := 63341835478) (y := 39619721408) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_309596 (atoms : Atoms) : Ideal.Paid params 20670 309596 221311883152 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 309596)
    (x := 118350326266) (y := 102961556886) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_309596 atoms)

private theorem M1996_309596 (atoms : Atoms) : Ideal.Paid params 1996 309596 389155370541 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 309596)
    (x := 167843487389) (y := 221311883152) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_309596 atoms)

private theorem M29_309596 (atoms : Atoms) : Ideal.Paid params 29 309596 803845811894 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 309596)
    (x := 414690441353) (y := 389155370541) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_309596 atoms)

private theorem budget : ticks 196085011386 ≤ params.sharpMainLo - ticks 803845811894 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 196085011386 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 803845811894) (amount := 196085011386)
    valid logRange (M29_309596 atoms) budget

end Ideal.G334
