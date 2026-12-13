import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G493 and Blocks.VerifiedGroups.V493. -/
namespace Ideal.G493

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨8692363979492392,8744518163369346,29,470096⟩
def heads : Array DesignQuote := #[
  ⟨1,4,4853780702978783175,1619568004992807793,6501587454127969698415354⟩,
  ⟨1,5,9403545899386453080,2565378716569972449,6039464816457109107106419⟩,
  ⟨2,5,12103223829967544127,2901194654613100574,5927917972881384136790470⟩,
  ⟨2,6,22055690481297657604,4558223140036352247,5578338132746746060175306⟩,
  ⟨2,7,35570406372728774147,6687891304082012888,5297479115886438545629790⟩,
  ⟨2,8,53242546896921529671,9329688434631304769,5089415279411587911063189⟩,
  ⟨3,8,80329325924359097899,12166041759051670544,5021796041578413723835676⟩,
  ⟨4,8,118871098890810885918,15692463344726080337,5005687240777942078027739⟩,
  ⟨5,8,161275037970174338979,19108830177018979738,5000933824148294707133593⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 6,17882810152,634527744⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 6,16692250134,556227348⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 6,13914318723,393708734⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12525381434,322497699⟩,
  ⟨22,24,8,.progression 5,11930129410,294065325⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10894920453,247833844⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86288671000 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,8,.progression 5,9640749142,197328413⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,8,.progression 5,8646084835,161593706⟩,
  ⟨35,66,8,.progression 5,8361059724,152101120⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,8,.progression 5,7602954599,128282581⟩,
  ⟨70,72,8,.progression 5,7168347991,115624246⟩,
  ⟨72,75,8,.progression 4,6971295284,110103286⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,8,.progression 4,6436878934,95376523⟩,
  ⟨79,80,8,.progression 4,6125006541,87337287⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 4,5707134534,77166944⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 67784425690 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 3,5233251069,66259898⟩,
  ⟨84,85,7,.progression 3,9953261505,121191793⟩,
  ⟨85,86,7,.progression 3,9398029037,109553620⟩,
  ⟨86,87,7,.progression 3,4490029715,50614809⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 2,7863139695,79917672⟩,
  ⟨90,91,7,.progression 1,3701018093,35891509⟩,
  ⟨91,92,7,.progression 1,3646886119,34948377⟩,
  ⟨92,93,7,.progression 1,6759994116,61087387⟩,
  ⟨93,94,7,.progression 1,3229221825,28200941⟩,
  ⟨94,95,7,.progression 1,3110716121,26438584⟩,
  ⟨95,96,7,.progression 1,5966194269,49231567⟩,
  ⟨96,97,7,.progression 1,5634006453,44705489⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,7,.progression 0,10405874019,77588842⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80177252524 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,7,.progression 0,2404326250,16895543⟩,
  ⟨129,130,7,.progression 0,6728537767,45010852⟩,
  ⟨130,131,7,.progression 0,6409101347,41479765⟩,
  ⟨131,132,7,.progression 0,2023392041,12641999⟩,
  ⟨132,133,7,.progression 12,3908292012,23848461⟩,
  ⟨133,134,7,.progression 12,5599212019,32966053⟩,
  ⟨134,135,6,.progression 12,3605175683,20670382⟩,
  ⟨135,136,6,.progression 12,1734947348,9669124⟩,
  ⟨136,137,6,.progression 12,6522080119,34789699⟩,
  ⟨137,138,6,.progression 12,1537536944,7881846⟩,
  ⟨138,139,6,.progression 12,4435427791,22168842⟩,
  ⟨139,140,6,.progression 12,4247924916,20671456⟩,
  ⟨140,141,6,.progression 12,4040325643,19092539⟩,
  ⟨141,142,6,.progression 12,3865045941,17823370⟩,
  ⟨142,143,6,.progression 12,3675257936,16516098⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61078709786 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 12,4676510736,20556585⟩,
  ⟨144,145,6,.progression 12,5557765223,23906520⟩,
  ⟨145,146,6,.progression 12,3156370281,13295656⟩,
  ⟨146,147,6,.progression 11,3045412753,12544145⟩,
  ⟨147,148,6,.progression 11,2905312035,11628400⟩,
  ⟨148,149,6,.progression 11,2764733684,10755430⟩,
  ⟨149,150,6,.progression 11,4422127381,16825275⟩,
  ⟨150,151,6,.progression 11,5050508116,18745644⟩,
  ⟨151,152,6,.progression 11,3992605815,14466658⟩,
  ⟨152,153,6,.progression 11,3831513082,13648152⟩,
  ⟨153,154,6,.progression 11,2918860153,10210616⟩,
  ⟨154,155,6,.progression 11,4166707299,14345802⟩,
  ⟨155,156,6,.progression 11,2669418146,9090355⟩,
  ⟨156,157,6,.progression 11,4425017993,14887079⟩,
  ⟨157,158,6,.progression 11,3025709903,10103974⟩,
  ⟨158,159,6,.progression 11,3484914562,11578702⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 60320076155 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,6,.progression 11,3316631310,10981278⟩,
  ⟨160,161,6,.progression 10,3689293055,12072587⟩,
  ⟨161,162,6,.progression 10,4520743980,14545373⟩,
  ⟨162,163,6,.progression 10,3826871890,12133059⟩,
  ⟨163,192,6,.progression 10,2747918686,8617216⟩,
  ⟨192,193,6,.progression 10,3490654942,10840548⟩,
  ⟨193,194,6,.progression 10,3337889325,10297783⟩,
  ⟨194,195,6,.progression 10,3615374421,11110928⟩,
  ⟨195,196,6,.progression 10,2284497913,7003977⟩,
  ⟨196,197,5,.progression 10,5072360446,15568193⟩,
  ⟨197,198,5,.progression 10,3108850962,9581166⟩,
  ⟨198,199,5,.progression 10,4292619313,13313765⟩,
  ⟨199,200,5,.progression 10,3137877135,9830410⟩,
  ⟨200,201,5,.progression 10,3006519889,9520470⟩,
  ⟨201,202,5,.progression 10,3153566983,10130437⟩,
  ⟨202,256,5,.progression 10,3014787730,9839682⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 55791844852 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,3926936790,13054825⟩,
  ⟨257,258,5,.progression 10,2760731574,9352829⟩,
  ⟨258,260,5,.progression 10,3581135474,12435496⟩,
  ⟨260,261,5,.progression 10,3875341126,13797438⟩,
  ⟨261,262,5,.progression 10,2832718744,10354061⟩,
  ⟨262,264,5,.progression 10,2910896860,10955158⟩,
  ⟨264,265,5,.progression 10,4578114032,17733411⟩,
  ⟨265,266,5,.progression 10,2847014563,11399617⟩,
  ⟨266,267,5,.progression 10,3265897820,13514854⟩,
  ⟨267,269,5,.progression 10,2599365718,11140388⟩,
  ⟨269,270,5,.progression 10,3491434265,15462537⟩,
  ⟨270,271,5,.progression 10,3488908609,16060852⟩,
  ⟨271,273,5,.progression 10,3347179142,15957543⟩,
  ⟨273,274,5,.progression 10,3486391806,17302175⟩,
  ⟨274,275,5,.progression 10,3197090951,16501384⟩,
  ⟨275,277,5,.progression 10,3197754207,17153622⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 53609087871 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,5,.progression 10,3185835224,17812016⟩,
  ⟨278,279,5,.progression 10,3174449624,18482159⟩,
  ⟨279,281,5,.progression 10,3501474748,21289784⟩,
  ⟨281,282,5,.progression 10,2913602215,18434220⟩,
  ⟨282,283,4,.progression 10,3427158936,22679148⟩,
  ⟨283,284,4,.progression 10,3180773312,21973251⟩,
  ⟨284,286,4,.progression 10,3247535969,23404035⟩,
  ⟨286,287,4,.progression 10,3573633999,26978762⟩,
  ⟨287,288,4,.progression 10,3057281835,24174503⟩,
  ⟨288,290,4,.progression 10,3448572335,28490060⟩,
  ⟨290,291,4,.progression 10,2728402486,23552349⟩,
  ⟨291,320,4,.progression 9,3645000309,32855904⟩,
  ⟨320,322,4,.progression 9,3034898354,28572139⟩,
  ⟨322,323,4,.progression 9,3060728471,30016218⟩,
  ⟨323,325,3,.progression 9,3629255292,37198925⟩,
  ⟨325,326,3,.progression 9,3530810814,37969416⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 52753296812 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,3,.geometry,3317506929,34804300⟩,
  ⟨327,328,3,.geometry,3117687731,31012469⟩,
  ⟨328,330,3,.geometry,3164310138,29842515⟩,
  ⟨330,331,3,.geometry,3197938376,28534491⟩,
  ⟨331,332,3,.geometry,3116242003,26297700⟩,
  ⟨332,334,3,.geometry,3556106264,28424196⟩,
  ⟨334,335,3,.geometry,3311842817,25052237⟩,
  ⟨335,336,2,.geometry,3222828999,23059419⟩,
  ⟨336,340,2,.geometry,3126967783,21199920⟩,
  ⟨340,341,2,.geometry,3558919596,22895329⟩,
  ⟨341,345,2,.geometry,3406393586,20769090⟩,
  ⟨345,349,2,.geometry,3059986436,17661189⟩,
  ⟨349,352,2,.geometry,3313673056,18136743⟩,
  ⟨352,384,2,.geometry,3358999234,17428191⟩,
  ⟨384,389,1,.geometry,3070308600,15052830⟩,
  ⟨389,394,1,.geometry,3380357735,15736611⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 52655976513 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,1,.geometry,3424953446,15074011⟩,
  ⟨398,402,1,.geometry,3434741843,14315459⟩,
  ⟨402,407,1,.geometry,3377406223,13313852⟩,
  ⟨407,411,1,.geometry,3129090122,11693959⟩,
  ⟨411,418,1,.geometry,3349400499,11831637⟩,
  ⟨418,452,1,.geometry,3190076599,10673234⟩,
  ⟨452,458,1,.geometry,3531408044,11162178⟩,
  ⟨458,463,1,.geometry,3197516658,9549010⟩,
  ⟨463,470,1,.geometry,3277118148,9250724⟩,
  ⟨470,475,0,.geometry,3690010987,9843096⟩,
  ⟨475,482,0,.geometry,3322575578,8395953⟩,
  ⟨482,516,0,.geometry,3381694330,8088243⟩,
  ⟨516,522,0,.geometry,3299433240,7478194⟩,
  ⟨522,528,0,.geometry,3329197606,7146213⟩,
  ⟨528,533,0,.geometry,3667065506,7442252⟩,
  ⟨533,540,0,.geometry,3227018437,6195554⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 53990160835 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,0,.geometry,3308086925,6010086⟩,
  ⟨546,581,0,.geometry,3470530647,5960815⟩,
  ⟨581,589,0,.geometry,3480749916,5650554⟩,
  ⟨589,596,0,.geometry,3413083960,5233764⟩,
  ⟨596,604,0,.geometry,3554161256,5146901⟩,
  ⟨604,611,0,.geometry,3510003422,4803700⟩,
  ⟨611,647,0,.geometry,3384281290,4367520⟩,
  ⟨647,654,0,.geometry,3463771312,4219058⟩,
  ⟨654,662,12,.geometry,3415576048,3940500⟩,
  ⟨662,674,12,.geometry,3632035232,3966749⟩,
  ⟨674,716,12,.geometry,3500876591,3618474⟩,
  ⟨716,728,12,.geometry,3592632628,3513067⟩,
  ⟨728,769,12,.geometry,3534764264,3271546⟩,
  ⟨769,782,12,.geometry,3493341475,3056523⟩,
  ⟨782,795,12,.geometry,3652768705,3022093⟩,
  ⟨795,837,12,.geometry,3550259272,2777506⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 56025481799 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,3576348113,2643601⟩,
  ⟨852,866,12,.geometry,3595030577,2509055⟩,
  ⟨866,910,12,.geometry,3593164252,2367643⟩,
  ⟨910,924,12,.geometry,3594868552,2235715⟩,
  ⟨924,968,12,.geometry,3729265320,2188705⟩,
  ⟨968,981,12,.geometry,3675694501,2033777⟩,
  ⟨981,1024,12,.geometry,3748483284,1954613⟩,
  ⟨1024,1037,12,.geometry,3648112868,1793496⟩,
  ⟨1037,1051,12,.geometry,3856659108,1784803⟩,
  ⟨1051,1097,12,.geometry,3722251701,1621932⟩,
  ⟨1097,1155,12,.geometry,3725838264,1528026⟩,
  ⟨1155,1182,12,.geometry,3883974213,1497128⟩,
  ⟨1182,1238,12,.geometry,3880843195,1406309⟩,
  ⟨1238,1291,12,.geometry,3942824744,1343065⟩,
  ⟨1291,1345,12,.geometry,3912307987,1251239⟩,
  ⟨1345,1349,12,.geometry,529898924,163296⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 206022 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 206022 56643888006 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1349,1372,12,.off,3542926617,0⟩,
  ⟨1372,1377,12,.off,4025403726,0⟩,
  ⟨1377,1410,12,.off,4044549515,0⟩,
  ⟨1410,1415,11,.off,4173038163,0⟩,
  ⟨1415,1420,11,.off,4088821591,0⟩,
  ⟨1420,1425,11,.off,4220840623,0⟩,
  ⟨1425,1429,11,.off,4147368430,0⟩,
  ⟨1429,1433,11,.off,4163273577,0⟩,
  ⟨1433,1439,11,.off,4327726485,0⟩,
  ⟨1439,1443,11,.off,4370385695,0⟩,
  ⟨1443,1476,11,.off,4345321076,0⟩,
  ⟨1476,1480,11,.off,4364561013,0⟩,
  ⟨1480,1485,11,.off,4350539997,0⟩,
  ⟨1485,1490,11,.off,4420479697,0⟩,
  ⟨1490,1495,11,.off,4546077878,0⟩,
  ⟨1495,1499,11,.off,4589669014,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 446767 206022 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 206022 446767 67720983097 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private def rowsL13 : List IndexedBlock := [
  ⟨1499,1539,11,.off,4546460356,0⟩,
  ⟨1539,1540,11,.off,198427111,0⟩]
private theorem checkedL13 : indexedCheck Publication.point pick params 470096 446767 rowsL13 = true := by decide +kernel
private theorem L13 (atoms : Atoms) : Ideal.Paid params 446767 470096 4744887467 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL13).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 147961678214 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 67784425690) (y := 80177252524) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 234250349214 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86288671000) (y := 147961678214) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M200_919 (atoms : Atoms) : Ideal.Paid params 200 919 121398785941 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 919)
    (x := 61078709786) (y := 60320076155) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M919_4345 (atoms : Atoms) : Ideal.Paid params 919 4345 109400932723 [] :=
  Ideal.Paid.append (o := params) (a := 919) (b := 1996) (c := 4345)
    (x := 55791844852) (y := 53609087871) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M200_4345 (atoms : Atoms) : Ideal.Paid params 200 4345 230799718664 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 919) (c := 4345)
    (x := 121398785941) (y := 109400932723) (xs := []) (ys := [])
    (by decide) (by decide) (M200_919 atoms) (M919_4345 atoms)

private theorem M29_4345 (atoms : Atoms) : Ideal.Paid params 29 4345 465050067878 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 4345)
    (x := 234250349214) (y := 230799718664) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_4345 atoms)

private theorem M9475_45110 (atoms : Atoms) : Ideal.Paid params 9475 45110 106646137348 [] :=
  Ideal.Paid.append (o := params) (a := 9475) (b := 20670) (c := 45110)
    (x := 52655976513) (y := 53990160835) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M4345_45110 (atoms : Atoms) : Ideal.Paid params 4345 45110 159399434160 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 45110)
    (x := 52753296812) (y := 106646137348) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M9475_45110 atoms)

private theorem M45110_206022 (atoms : Atoms) : Ideal.Paid params 45110 206022 112669369805 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 206022)
    (x := 56025481799) (y := 56643888006) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M206022_470096 (atoms : Atoms) : Ideal.Paid params 206022 470096 72465870564 [] :=
  Ideal.Paid.append (o := params) (a := 206022) (b := 446767) (c := 470096)
    (x := 67720983097) (y := 4744887467) (xs := []) (ys := [])
    (by decide) (by decide) (L12 atoms) (L13 atoms)

private theorem M45110_470096 (atoms : Atoms) : Ideal.Paid params 45110 470096 185135240369 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 206022) (c := 470096)
    (x := 112669369805) (y := 72465870564) (xs := []) (ys := [])
    (by decide) (by decide) (M45110_206022 atoms) (M206022_470096 atoms)

private theorem M4345_470096 (atoms : Atoms) : Ideal.Paid params 4345 470096 344534674529 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 45110) (c := 470096)
    (x := 159399434160) (y := 185135240369) (xs := []) (ys := [])
    (by decide) (by decide) (M4345_45110 atoms) (M45110_470096 atoms)

private theorem M29_470096 (atoms : Atoms) : Ideal.Paid params 29 470096 809584742407 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 4345) (c := 470096)
    (x := 465050067878) (y := 344534674529) (xs := []) (ys := [])
    (by decide) (by decide) (M29_4345 atoms) (M4345_470096 atoms)

private theorem budget : ticks 190374001449 ≤ params.sharpMainLo - ticks 809584742407 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 190374001449 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 809584742407) (amount := 190374001449)
    valid logRange (M29_470096 atoms) budget

end Ideal.G493
