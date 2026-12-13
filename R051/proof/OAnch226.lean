import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G226 and Blocks.VerifiedGroups.V226. -/
namespace Ideal.G226

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨910506243500000,922342824665500,29,183461⟩
def heads : Array DesignQuote := #[
  ⟨1,4,14997134494202419811,5004108178921960346,6501587772904330979048936⟩,
  ⟨1,5,29054924688803562570,7926454818843577607,6039465112575346669263595⟩,
  ⟨2,5,37396339770554936048,8964052052793275422,5927918263530419422074030⟩,
  ⟨2,6,68147304455809879243,14083904859869434653,5578338406255692067042447⟩,
  ⟨2,7,109904851114926219105,20664110103018784083,5297479375624714533940149⟩,
  ⟨2,8,164507944583070375354,28826680978264608805,5089415528948381080984288⟩,
  ⟨3,8,248200185465598686466,37590387611940343322,5021796287799798965906306⟩,
  ⟨4,8,367285848404728015983,48486253080262328281,5005687486209504074621829⟩,
  ⟨5,8,498304750931753194833,59042073616955708304,5000934069346794106701819⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17929480464,662293028⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16738448653,583167899⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13958437702,419068063⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12568504331,347925127⟩,
  ⟨22,24,7,.progression 4,11972835889,319677598⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10936921107,271757254⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86708517115 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9681931799,219458201⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 3,8686654533,181215638⟩,
  ⟨35,66,7,.progression 3,8401464486,170837864⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7642927793,144805335⟩,
  ⟨70,72,7,.progression 2,7208084070,130601414⟩,
  ⟨72,75,7,.progression 2,7010931551,124227162⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6476249282,107771703⟩,
  ⟨79,80,7,.progression 1,6164231743,98685479⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5746534672,87094968⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68283707693 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,6,.progression 1,5272880828,74977995⟩,
  ⟨84,85,6,.progression 1,10031096529,137752746⟩,
  ⟨85,86,6,.progression 0,9474333410,124968463⟩,
  ⟨86,87,6,.progression 0,4527611480,57630555⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7935306536,91524779⟩,
  ⟨90,91,6,.progression 0,3736493842,41323774⟩,
  ⟨91,92,6,.progression 0,3682222382,40315288⟩,
  ⟨92,93,6,.progression 0,6829286420,71215941⟩,
  ⟨93,94,6,.progression 12,3263485009,32892312⟩,
  ⟨94,95,6,.progression 12,3144682239,30799114⟩,
  ⟨95,96,6,.progression 12,6033494078,57268129⟩,
  ⟨96,97,6,.progression 12,5700491937,51892059⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10536788139,90818459⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81071552443 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2436597396,19964125⟩,
  ⟨129,130,6,.progression 12,6824257174,53681773⟩,
  ⟨130,131,6,.progression 12,6504118827,49821773⟩,
  ⟨131,132,6,.progression 12,2054822342,15313612⟩,
  ⟨132,133,6,.progression 12,3970864097,29119571⟩,
  ⟨133,134,6,.progression 12,5692532140,40928781⟩,
  ⟨134,135,6,.progression 12,3667339747,26007114⟩,
  ⟨135,136,6,.progression 11,1766128841,12270179⟩,
  ⟨136,137,6,.progression 11,6647450584,44448097⟩,
  ⟨137,138,6,.progression 11,1569031682,10140771⟩,
  ⟨138,139,6,.progression 11,4530218063,28665208⟩,
  ⟨139,140,6,.progression 11,4343052491,26884817⟩,
  ⟨140,141,6,.progression 11,4135843773,25009216⟩,
  ⟨141,142,6,.progression 11,3960910438,23503137⟩,
  ⟨142,143,6,.progression 11,3771515107,21953622⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62302394498 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4805340391,27537447⟩,
  ⟨144,145,6,.progression 11,5719459094,32306901⟩,
  ⟨145,146,6,.progression 11,3253814819,18147207⟩,
  ⟨146,147,5,.progression 11,3142081689,17417114⟩,
  ⟨147,148,5,.progression 11,3000333446,16535943⟩,
  ⟨148,149,5,.progression 11,2858114111,15699434⟩,
  ⟨149,150,5,.progression 10,4575608912,24840288⟩,
  ⟨150,151,5,.progression 10,5231740907,27907400⟩,
  ⟨151,152,5,.progression 10,4141169563,21739057⟩,
  ⟨152,153,5,.progression 10,3978257615,20665320⟩,
  ⟨153,154,5,.progression 10,3034617720,15605129⟩,
  ⟨154,155,5,.progression 10,4338000141,22139658⟩,
  ⟨155,156,5,.progression 10,2782425145,14142070⟩,
  ⟨156,157,5,.progression 10,4620107864,23419808⟩,
  ⟨157,158,5,.progression 10,3163614610,16041005⟩,
  ⟨158,159,5,.progression 10,3648855974,18542311⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62626228093 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3478814797,17771351⟩,
  ⟨160,161,5,.progression 10,3876653891,19956088⟩,
  ⟨161,162,5,.progression 10,4759381089,24753063⟩,
  ⟨162,163,5,.progression 10,4037086161,21271516⟩,
  ⟨163,192,5,.progression 10,2904383265,15514532⟩,
  ⟨192,193,5,.progression 10,3697610300,20101619⟩,
  ⟨193,194,5,.progression 10,3543406775,19618710⟩,
  ⟨194,195,5,.progression 10,3845290802,21654090⟩,
  ⟨195,196,5,.progression 10,2436640449,14086757⟩,
  ⟨196,197,5,.progression 10,5426790134,32210892⟩,
  ⟨197,198,5,.progression 10,3337570897,20351438⟩,
  ⟨198,199,5,.progression 10,4624185649,28968472⟩,
  ⟨199,200,5,.progression 10,3393967510,21957586⟩,
  ⟨200,201,5,.progression 10,3263484605,21719210⟩,
  ⟨201,202,4,.progression 10,3433062126,23636753⟩,
  ⟨202,256,4,.progression 10,3289180356,23429214⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 59694510097 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,4,.progression 10,4294375095,31701789⟩,
  ⟨257,258,4,.progression 10,3025858524,23105679⟩,
  ⟨258,260,4,.progression 10,3936041289,31316338⟩,
  ⟨260,261,4,.progression 10,4270990462,35329190⟩,
  ⟨261,262,4,.progression 10,3130613547,26919502⟩,
  ⟨262,264,4,.progression 10,3226764063,28907064⟩,
  ⟨264,265,4,.progression 10,5089875900,47397875⟩,
  ⟨265,266,4,.progression 10,3175943891,30868842⟩,
  ⟨266,267,3,.progression 10,3652891861,37018071⟩,
  ⟨267,269,3,.progression 10,2910408646,30845954⟩,
  ⟨269,270,3,.progression 10,3913073564,43201893⟩,
  ⟨270,271,3,.progression 10,3914850481,45302935⟩,
  ⟨271,273,3,.progression 10,3759892776,45359955⟩,
  ⟨273,274,3,.progression 10,3921239915,49573563⟩,
  ⟨274,275,3,.progression 10,3600417872,47608014⟩,
  ⟨275,277,3,.progression 9,3605765003,49770215⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 60033229768 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 9,3597384033,51835492⟩,
  ⟨278,279,3,.progression 9,3589609320,53928937⟩,
  ⟨279,281,2,.progression 9,3955983431,62282052⟩,
  ⟨281,282,2,.progression 9,3287342738,54044734⟩,
  ⟨282,283,2,.geometry,3868033217,64682907⟩,
  ⟨283,284,2,.geometry,3591511758,56998046⟩,
  ⟨284,286,2,.geometry,3668524068,55301433⟩,
  ⟨286,287,2,.geometry,4038943981,57542046⟩,
  ⟨287,288,1,.geometry,3455427098,46552996⟩,
  ⟨288,290,1,.geometry,3896274340,49800327⟩,
  ⟨290,291,1,.geometry,3081462875,37355057⟩,
  ⟨291,320,1,.geometry,4115050691,47247150⟩,
  ⟨320,322,1,.geometry,3424836228,37174659⟩,
  ⟨322,323,1,.geometry,3452586445,35548609⟩,
  ⟨323,325,1,.geometry,4097442329,39908258⟩,
  ⟨325,326,1,.geometry,3994914789,36679377⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 59902209421 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3761481103,32671643⟩,
  ⟨327,328,1,.geometry,3542612355,29112159⟩,
  ⟨328,330,1,.geometry,3603697182,28013895⟩,
  ⟨330,331,0,.geometry,3649774105,26786022⟩,
  ⟨331,332,0,.geometry,3553109167,24686293⟩,
  ⟨332,334,0,.geometry,4050709595,26682487⟩,
  ⟨334,335,0,.geometry,3768642164,23517147⟩,
  ⟨335,336,0,.geometry,3664408703,21646441⟩,
  ⟨336,340,0,.geometry,3561798512,19900885⟩,
  ⟨340,341,0,.geometry,4061178503,21492408⟩,
  ⟨341,345,0,.geometry,3894620475,19496455⟩,
  ⟨345,349,0,.geometry,3505716924,16578994⟩,
  ⟨349,352,0,.geometry,3804140410,17025409⟩,
  ⟨352,384,0,.geometry,3864413744,16360275⟩,
  ⟨384,389,0,.geometry,3542781573,14130465⟩,
  ⟨389,394,0,.geometry,3912703856,14772349⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 60094661698 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3978179706,14150350⟩,
  ⟨398,402,0,.geometry,4003545014,13438280⟩,
  ⟨402,407,12,.geometry,3942094856,12498048⟩,
  ⟨407,411,12,.geometry,3649578728,10977414⟩,
  ⟨411,418,12,.geometry,3903410623,11106658⟩,
  ⟨418,452,12,.geometry,3714779076,10019237⟩,
  ⟨452,458,12,.geometry,4108727486,10478223⟩,
  ⟨458,463,12,.geometry,3716972584,8963902⟩,
  ⟨463,470,12,.geometry,3806080420,8683895⟩,
  ⟨470,475,12,.geometry,4287704869,9239972⟩,
  ⟨475,482,12,.geometry,3870380548,7881502⟩,
  ⟨482,516,12,.geometry,3949578211,7592649⟩,
  ⟨516,522,12,.geometry,3863734360,7019981⟩,
  ⟨522,528,12,.geometry,3909404124,6708344⟩,
  ⟨528,533,12,.geometry,4318876837,6986246⟩,
  ⟨533,540,12,.geometry,3812086731,5815938⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 62986694812 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3919948510,5641837⟩,
  ⟨546,581,12,.geometry,4125777091,5595587⟩,
  ⟨581,589,12,.geometry,4151793578,5304339⟩,
  ⟨589,596,12,.geometry,4085258830,4913088⟩,
  ⟨596,604,12,.geometry,4269401405,4831550⟩,
  ⟨604,611,12,.geometry,4231693458,4509380⟩,
  ⟨611,647,12,.geometry,4095927490,4099927⟩,
  ⟨647,654,12,.geometry,4208499041,3960564⟩,
  ⟨654,662,12,.geometry,4181649154,3699077⟩,
  ⟨662,674,12,.geometry,4485795631,3723720⟩,
  ⟨674,716,12,.geometry,4363116311,3396787⟩,
  ⟨716,728,12,.geometry,4519484665,3297841⟩,
  ⟨728,769,11,.geometry,4478902683,3071121⟩,
  ⟨769,782,11,.geometry,4437653640,2869274⟩,
  ⟨782,795,11,.geometry,4652272954,2836958⟩,
  ⟨795,833,11,.geometry,3507689588,2030118⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 97342 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 97342 67778645197 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨833,837,11,.off,1025393259,0⟩,
  ⟨837,852,11,.off,4579961787,0⟩,
  ⟨852,866,11,.off,4617316749,0⟩,
  ⟨866,910,11,.off,4628758738,0⟩,
  ⟨910,924,11,.off,4645281350,0⟩,
  ⟨924,968,11,.off,4834267084,0⟩,
  ⟨968,981,11,.off,4780596072,0⟩,
  ⟨981,1024,11,.off,4891873883,0⟩,
  ⟨1024,1037,11,.off,4777334888,0⟩,
  ⟨1037,1051,11,.off,5068710207,0⟩,
  ⟨1051,1097,11,.off,4910034710,0⟩,
  ⟨1097,1155,11,.off,4933261919,0⟩,
  ⟨1155,1182,11,.off,5162774459,0⟩,
  ⟨1182,1231,11,.off,3902424364,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 183461 97342 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 97342 183461 62757989469 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149355260136 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68283707693) (y := 81071552443) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236063777251 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86708517115) (y := 149355260136) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 122320738190 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62626228093) (y := 59694510097) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 184623132688 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62302394498) (y := 122320738190) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 420686909939 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236063777251) (y := 184623132688) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 119996871119 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 59902209421) (y := 60094661698) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 180030100887 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 60033229768) (y := 119996871119) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_183461 (atoms : Atoms) : Ideal.Paid params 45110 183461 130536634666 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 97342) (c := 183461)
    (x := 67778645197) (y := 62757989469) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_183461 (atoms : Atoms) : Ideal.Paid params 20670 183461 193523329478 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 183461)
    (x := 62986694812) (y := 130536634666) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_183461 atoms)

private theorem M1996_183461 (atoms : Atoms) : Ideal.Paid params 1996 183461 373553430365 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 183461)
    (x := 180030100887) (y := 193523329478) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_183461 atoms)

private theorem M29_183461 (atoms : Atoms) : Ideal.Paid params 29 183461 794240340304 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 183461)
    (x := 420686909939) (y := 373553430365) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_183461 atoms)

private theorem budget : ticks 205632674514 ≤ params.sharpMainLo - ticks 794240340304 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 205632674514 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 794240340304) (amount := 205632674514)
    valid logRange (M29_183461 atoms) budget

end Ideal.G226
