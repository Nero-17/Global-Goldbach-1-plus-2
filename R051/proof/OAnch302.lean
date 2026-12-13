import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G302 and Blocks.VerifiedGroups.V302. -/
namespace Ideal.G302

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2127119144653164,2152644574389001,29,237032⟩
def heads : Array DesignQuote := #[
  ⟨1,4,9811909122502878275,3273951487319277520,6501587609947764422941695⟩,
  ⟨1,5,19009250779751050899,5185904783719643001,6039464961201477245820839⟩,
  ⟨2,5,24466642710357738161,5864755617048312093,5927918114952373444446839⟩,
  ⟨2,6,44585533669816084196,9214433344477828807,5578338266439557066926537⟩,
  ⟨2,7,71905505463924157551,13519550654574831530,5297479242848063567038431⟩,
  ⟨2,8,107629704541737547451,18859935015153789044,5089415401386667028436603⟩,
  ⟨3,8,162385561493081426312,24593614092797874514,5021796161932901588236807⟩,
  ⟨4,8,240297656702817582638,31722263930125828956,5005687360746359609345202⟩,
  ⟨5,8,326017107423408332550,38628438439212440224,5000933944002789845082106⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17905622873,650012852⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16715204316,570749011⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13937645845,406282378⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12548924054,334926775⟩,
  ⟨22,24,8,.progression 5,11953771346,306588261⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 5,10917907562,260531809⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86508167082 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9662704641,210039356⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8667237531,172927718⟩,
  ⟨35,66,7,.progression 4,8381986968,163073449⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7623285247,138354393⟩,
  ⟨70,72,7,.progression 3,7188341038,124498470⟩,
  ⟨72,75,7,.progression 3,6991138563,118504597⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6456318085,103032122⟩,
  ⟨79,80,7,.progression 3,6144214159,94588603⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5726393552,83371194⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68050009686 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5252653031,71444452⟩,
  ⟨84,85,7,.progression 1,9992232111,130697944⟩,
  ⟨85,86,7,.progression 1,9437187586,118103521⟩,
  ⟨86,87,7,.progression 1,4509683913,54548021⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7902886625,87075792⟩,
  ⟨90,91,7,.progression 0,3720990075,39108959⟩,
  ⟨91,92,7,.progression 0,3666883573,38095217⟩,
  ⟨92,93,6,.progression 0,6799185503,66722717⟩,
  ⟨93,94,6,.progression 0,3248373728,30844079⟩,
  ⟨94,95,6,.progression 0,3129520810,28950766⟩,
  ⟨95,96,6,.progression 0,6003058812,53985719⟩,
  ⟨96,97,6,.progression 0,5669905158,49125159⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10475187686,85666769⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80662117726 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2421091963,18659855⟩,
  ⟨129,130,6,.progression 12,6777464282,49725740⟩,
  ⟨130,131,6,.progression 12,6457131970,45835512⟩,
  ⟨131,132,6,.progression 12,2039087852,13973594⟩,
  ⟨132,133,6,.progression 12,3939301622,26425010⟩,
  ⟨133,134,6,.progression 12,5645004558,36858282⟩,
  ⟨134,135,6,.progression 12,3635561840,23279008⟩,
  ⟨135,136,6,.progression 12,1750189044,10981006⟩,
  ⟨136,137,6,.progression 12,6583361935,40086495⟩,
  ⟨137,138,6,.progression 12,1552931756,9217670⟩,
  ⟨138,139,6,.progression 12,4481761830,26199638⟩,
  ⟨139,140,6,.progression 11,4294423831,24518362⟩,
  ⟨140,141,6,.progression 11,4087015463,22624039⟩,
  ⟨141,142,6,.progression 11,3911905067,21101369⟩,
  ⟨142,143,6,.progression 11,3722309003,19533022⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61687560618 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4739483424,24286644⟩,
  ⟨144,145,6,.progression 11,5636802132,28211885⟩,
  ⟨145,146,6,.progression 11,3204001741,15669638⟩,
  ⟨146,147,6,.progression 11,3093181642,14926081⟩,
  ⟨147,148,6,.progression 11,2953260936,14027236⟩,
  ⟨148,149,6,.progression 11,2812872370,13172089⟩,
  ⟨149,150,6,.progression 11,4502621289,20877696⟩,
  ⟨150,151,6,.progression 11,5147479460,23644124⟩,
  ⟨151,152,6,.progression 11,4073751955,18580369⟩,
  ⟨152,153,6,.progression 11,3912922833,17786615⟩,
  ⟨153,154,6,.progression 10,2984238490,13411994⟩,
  ⟨154,155,5,.progression 10,4264403750,18824998⟩,
  ⟨155,156,5,.progression 10,2733197027,11918917⟩,
  ⟨156,157,5,.progression 10,4533568190,19497358⟩,
  ⟨157,158,5,.progression 10,3101575309,13220849⟩,
  ⟨158,159,5,.progression 10,3574154562,15137349⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61550708952 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3403806449,14341288⟩,
  ⟨160,161,5,.progression 10,3788798584,15926089⟩,
  ⟨161,162,5,.progression 10,4645975741,19534953⟩,
  ⟨162,163,5,.progression 10,3935875484,16599991⟩,
  ⟨163,192,5,.progression 10,2828203510,11988665⟩,
  ⟨192,193,5,.progression 10,3595633364,15367415⟩,
  ⟨193,194,5,.progression 10,3441055800,14853908⟩,
  ⟨194,195,5,.progression 10,3729788883,16264489⟩,
  ⟨195,196,5,.progression 10,2359301917,10466082⟩,
  ⟨196,197,5,.progression 10,5245607750,23703243⟩,
  ⟨197,198,5,.progression 10,3220650604,14845739⟩,
  ⟨198,199,5,.progression 10,4454690876,20965879⟩,
  ⟨199,200,5,.progression 10,3263055608,15758246⟩,
  ⟨200,201,5,.progression 10,3132125745,15483287⟩,
  ⟨201,202,5,.progression 10,3292257033,16732404⟩,
  ⟨202,256,5,.progression 10,3153974622,16482326⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57750115974 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4117428299,22169572⟩,
  ⟨257,258,5,.progression 10,2900893479,16075304⟩,
  ⟨258,260,5,.progression 10,3773023026,21664564⟩,
  ⟨260,261,5,.progression 10,4093610270,24322287⟩,
  ⟨261,262,5,.progression 10,3000227186,18451347⟩,
  ⟨262,264,5,.progression 10,3091960149,19730157⟩,
  ⟨264,265,4,.progression 10,4872486169,32233578⟩,
  ⟨265,266,4,.progression 10,3033618509,20916290⟩,
  ⟨266,267,4,.progression 10,3484003243,25003366⟩,
  ⟨267,269,4,.progression 10,2776408900,20772586⟩,
  ⟨269,270,4,.progression 10,3733618812,29021699⟩,
  ⟨270,271,4,.progression 10,3736158993,30354556⟩,
  ⟨271,273,4,.progression 10,3589017656,30329617⟩,
  ⟨273,274,4,.progression 10,3743934350,33076621⟩,
  ⟨274,275,4,.progression 10,3438443005,31706490⟩,
  ⟨275,277,4,.progression 10,3444376459,33108446⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 57238144985 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3436214798,34529294⟩,
  ⟨278,279,3,.progression 10,3421381391,35966269⟩,
  ⟨279,281,3,.progression 10,3770740206,41583665⟩,
  ⟨281,282,3,.progression 10,3135218278,36116742⟩,
  ⟨282,283,3,.progression 9,3691420462,44459495⟩,
  ⟨283,284,3,.progression 9,3429711388,43078207⟩,
  ⟨284,286,3,.progression 9,3505527145,45886274⟩,
  ⟨286,287,3,.progression 9,3862335143,52899232⟩,
  ⟨287,288,3,.progression 9,3308533603,47404929⟩,
  ⟨288,290,3,.geometry,3736717432,51025224⟩,
  ⟨290,291,2,.geometry,2955009956,38273848⟩,
  ⟨291,320,2,.geometry,3941684782,48409248⟩,
  ⟨320,322,2,.geometry,3276534348,38089013⟩,
  ⟨322,323,2,.geometry,3299143204,36422968⟩,
  ⟨323,325,2,.geometry,3910249684,40889846⟩,
  ⟨325,326,2,.geometry,3806945935,37581547⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 57159983556 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3578400525,33475238⟩,
  ⟨327,328,1,.geometry,3362381554,29828205⟩,
  ⟨328,330,1,.geometry,3412156518,28702927⟩,
  ⟨330,331,1,.geometry,3447872707,27444853⟩,
  ⟨331,332,1,.geometry,3359242117,25293478⟩,
  ⟨332,334,1,.geometry,3832781273,27338770⟩,
  ⟨334,335,1,.geometry,3568908589,24095575⟩,
  ⟨335,336,1,.geometry,3473279494,22178857⟩,
  ⟨336,340,1,.geometry,3379165335,20390367⟩,
  ⟨340,341,1,.geometry,3856550139,22021034⟩,
  ⟨341,345,1,.geometry,3702045704,19975988⟩,
  ⟨345,349,1,.geometry,3335853034,16986769⟩,
  ⟨349,352,0,.geometry,3612042190,17444163⟩,
  ⟨352,384,0,.geometry,3660513176,16762669⟩,
  ⟨384,389,0,.geometry,3346968823,14478014⟩,
  ⟨389,394,0,.geometry,3687148163,15135685⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 56976861933 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3738291897,14498387⟩,
  ⟨398,402,0,.geometry,3751504354,13768803⟩,
  ⟨402,407,0,.geometry,3691518177,12805444⟩,
  ⟨407,411,0,.geometry,3422533149,11247409⟩,
  ⟨411,418,0,.geometry,3666341706,11379830⟩,
  ⟨418,452,0,.geometry,3494636838,10265663⟩,
  ⟨452,458,0,.geometry,3871785724,10735937⟩,
  ⟨458,463,0,.geometry,3508729834,9184370⟩,
  ⟨463,470,0,.geometry,3599246299,8897475⟩,
  ⟨470,475,0,.geometry,4062358069,9467228⟩,
  ⟨475,482,12,.geometry,3668029394,8075345⟩,
  ⟨482,516,12,.geometry,3733572641,7779387⟩,
  ⟨516,522,12,.geometry,3643031645,7192634⟩,
  ⟨522,528,12,.geometry,3676196022,6873330⟩,
  ⟨528,533,12,.geometry,4049638542,7158065⟩,
  ⟨533,540,12,.geometry,3564011759,5958974⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 59296714331 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3653898235,5780589⟩,
  ⟨546,581,12,.geometry,3833717244,5733200⟩,
  ⟨581,589,12,.geometry,3845421912,5434788⟩,
  ⟨589,596,12,.geometry,3771098217,5033914⟩,
  ⟨596,604,12,.geometry,3927445687,4950368⟩,
  ⟨604,611,12,.geometry,3879130417,4620274⟩,
  ⟨611,647,12,.geometry,3740688854,4200750⟩,
  ⟨647,654,12,.geometry,3829077311,4057958⟩,
  ⟨654,662,12,.geometry,3790037113,3790038⟩,
  ⟨662,674,12,.geometry,4049358365,3815285⟩,
  ⟨674,716,12,.geometry,3922344466,3480310⟩,
  ⟨716,728,12,.geometry,4045683386,3378929⟩,
  ⟨728,769,12,.geometry,4001249788,3146632⟩,
  ⟨769,782,12,.geometry,3976005491,2939820⟩,
  ⟨782,795,12,.geometry,4180737048,2906706⟩,
  ⟨795,837,12,.geometry,4086742886,2671460⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 62598577441 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4141351533,2542668⟩,
  ⟨852,866,12,.geometry,4188757784,2413261⟩,
  ⟨866,910,12,.geometry,4213116516,2277250⟩,
  ⟨910,924,12,.geometry,4242558726,2150361⟩,
  ⟨924,968,11,.geometry,4425280820,2105147⟩,
  ⟨968,975,11,.geometry,2457778257,1115947⟩,
  ⟨975,981,11,.off,1900942569,0⟩,
  ⟨981,1024,11,.off,4444097855,0⟩,
  ⟨1024,1037,11,.off,4323113049,0⟩,
  ⟨1037,1051,11,.off,4568049585,0⟩,
  ⟨1051,1097,11,.off,4406702778,0⟩,
  ⟨1097,1155,11,.off,4408752755,0⟩,
  ⟨1155,1182,11,.off,4593498305,0⟩,
  ⟨1182,1238,11,.off,4587399463,0⟩,
  ⟨1238,1291,11,.off,4658199499,0⟩,
  ⟨1291,1345,11,.off,4619625688,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 66191829816 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4806979804,0⟩,
  ⟨1372,1377,11,.off,4747826619,0⟩,
  ⟨1377,1410,11,.off,4767716157,0⟩,
  ⟨1410,1411,11,.off,31174513,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 237032 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 237032 14353697093 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148712127412 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68050009686) (y := 80662117726) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235220294494 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86508167082) (y := 148712127412) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 119300824926 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61550708952) (y := 57750115974) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 180988385544 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61687560618) (y := 119300824926) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 416208680038 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235220294494) (y := 180988385544) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 114136845489 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 57159983556) (y := 56976861933) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 171374990474 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 57238144985) (y := 114136845489) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 121895291772 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 59296714331) (y := 62598577441) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_237032 (atoms : Atoms) : Ideal.Paid params 98458 237032 80545526909 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 237032)
    (x := 66191829816) (y := 14353697093) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_237032 (atoms : Atoms) : Ideal.Paid params 20670 237032 202440818681 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 237032)
    (x := 121895291772) (y := 80545526909) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_237032 atoms)

private theorem M1996_237032 (atoms : Atoms) : Ideal.Paid params 1996 237032 373815809155 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 237032)
    (x := 171374990474) (y := 202440818681) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_237032 atoms)

private theorem M29_237032 (atoms : Atoms) : Ideal.Paid params 29 237032 790024489193 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 237032)
    (x := 416208680038) (y := 373815809155) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_237032 atoms)

private theorem budget : ticks 209892305729 ≤ params.sharpMainLo - ticks 790024489193 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 209892305729 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 790024489193) (amount := 209892305729)
    valid logRange (M29_237032 atoms) budget

end Ideal.G302
