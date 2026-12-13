import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G204 and Blocks.VerifiedGroups.V204. -/
namespace Ideal.G204

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨694107300126618,703130695028264,29,153488⟩
def heads : Array DesignQuote := #[
  ⟨1,4,17176574809427241908,5731322366440312420,6501587841397736813451558⟩,
  ⟨1,5,33277295770664149568,9078354457078027678,6039465176200348657593481⟩,
  ⟨2,5,42830915202506820295,10266738884765126579,5927918325980289447558773⟩,
  ⟨2,6,78050724338423844404,16130626286255977721,5578338465022782458967858⟩,
  ⟨2,7,125876633782648652945,23667089555512136572,5297479431432990519416182⟩,
  ⟨2,8,188414854021212941372,33015873265265795788,5089415582564730726672871⟩,
  ⟨3,8,284269553971171825571,43053151846506950979,5021796340703788448511950⟩,
  ⟨4,8,420661173324291482926,55532441907292889329,5005687538943789367517354⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,7,.progression 5,17937553194,667454596⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16746125358,588387770⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13966249026,424442104⟩,
  ⟨18,19,8,.geometry,0,0⟩,
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12576393443,352964304⟩,
  ⟨22,24,7,.progression 4,11980760851,323507014⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10944912825,275641822⟩,
  ⟨27,28,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86784392307 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,7,.progression 3,9690013303,222898211⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,7,.progression 3,8694815831,183860769⟩,
  ⟨35,66,7,.progression 3,8409651220,173497177⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,7,.progression 2,7651183892,146998486⟩,
  ⟨70,72,7,.progression 2,7216382405,132247553⟩,
  ⟨72,75,7,.progression 2,7019250882,125880789⟩,
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,7,.progression 1,6484626706,109270174⟩,
  ⟨79,80,7,.progression 1,6172645477,100119614⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 1,5754126603,88545630⟩,
  ⟨82,83,8,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68376014722 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,6,.progression 1,5278961662,76448844⟩,
  ⟨84,85,6,.progression 0,10043315000,140314743⟩,
  ⟨85,86,6,.progression 0,9486615928,126760070⟩,
  ⟨86,87,6,.progression 0,4533778271,58533049⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7947789563,93368922⟩,
  ⟨90,91,6,.progression 0,3742768928,42254698⟩,
  ⟨91,92,6,.progression 0,3688506149,41248422⟩,
  ⟨92,93,6,.progression 11,6841938351,72386604⟩,
  ⟨93,94,6,.progression 11,3269836539,33414798⟩,
  ⟨94,95,6,.progression 11,3151054848,31324866⟩,
  ⟨95,96,6,.progression 11,6046286542,58326958⟩,
  ⟨96,97,6,.progression 11,5713348084,52960814⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 11,10562679865,92983802⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81227206320 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 11,2443114595,20512331⟩,
  ⟨129,130,6,.progression 11,6843925028,55344561⟩,
  ⟨130,131,6,.progression 11,6523868208,51497267⟩,
  ⟨131,132,6,.progression 11,2061435817,15876845⟩,
  ⟨132,133,6,.progression 11,3984130345,30252140⟩,
  ⟨133,134,6,.progression 10,5712508797,42484492⟩,
  ⟨134,135,6,.progression 10,3680696545,26767090⟩,
  ⟨135,136,6,.progression 10,1772828611,12591106⟩,
  ⟨136,137,6,.progression 10,6674388141,45744797⟩,
  ⟨137,138,6,.progression 10,1575798757,10468012⟩,
  ⟨138,139,6,.progression 10,4550585048,29653082⟩,
  ⟨139,140,6,.progression 10,4363491950,27879478⟩,
  ⟨140,141,6,.progression 10,4156367148,26011746⟩,
  ⟨141,142,6,.progression 10,3981508234,24512642⟩,
  ⟨142,143,6,.progression 10,3792197274,22971042⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62559411129 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,5,.progression 10,4832468076,28903815⟩,
  ⟨144,145,5,.progression 10,5749370031,34028106⟩,
  ⟨145,146,5,.progression 10,3269280885,19188571⟩,
  ⟨146,147,5,.progression 10,3157058049,18464138⟩,
  ⟨147,148,5,.progression 9,3015370487,17586786⟩,
  ⟨148,149,5,.progression 9,2873215126,16440724⟩,
  ⟨149,150,5,.progression 9,4600865844,25958713⟩,
  ⟨150,151,5,.progression 9,5262176865,29259936⟩,
  ⟨151,152,5,.progression 9,4166646353,22875443⟩,
  ⟨152,153,5,.progression 9,4003823265,21808959⟩,
  ⟨153,154,5,.progression 9,3055154693,16526941⟩,
  ⟨154,155,5,.progression 9,4368933964,23532866⟩,
  ⟨155,156,5,.progression 9,2803116566,15076500⟩,
  ⟨156,157,5,.progression 9,4656481971,25068480⟩,
  ⟨157,158,5,.progression 9,3189690790,17226365⟩,
  ⟨158,159,5,.progression 9,3680254256,19973474⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63035827038 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 9,3510342090,19213065⟩,
  ⟨160,161,5,.progression 9,3913580981,21649965⟩,
  ⟨161,162,5,.progression 9,4807047298,26946324⟩,
  ⟨162,163,5,.progression 9,4079626740,23235037⟩,
  ⟨163,192,5,.progression 9,2936402920,16996514⟩,
  ⟨192,193,5,.progression 9,3740472951,22091485⟩,
  ⟨193,194,5,.progression 9,3586426642,21621438⟩,
  ⟨194,195,5,.progression 9,3893838235,23919431⟩,
  ⟨195,196,5,.progression 9,2469147157,15608588⟩,
  ⟨196,197,5,.progression 9,5502944190,35786801⟩,
  ⟨197,198,5,.progression 9,3386714497,22665577⟩,
  ⟨198,199,4,.progression 9,4693502248,32332098⟩,
  ⟨199,200,4,.progression 9,3440282361,24563274⟩,
  ⟨200,201,4,.progression 9,3304180862,24340274⟩,
  ⟨201,202,4,.progression 9,3475481189,26538768⟩,
  ⟨202,256,4,.progression 9,3331755974,26349109⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 60455604083 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,4,.progression 9,4352650552,35708341⟩,
  ⟨257,258,4,.progression 9,3068741367,26060665⟩,
  ⟨258,260,4,.progression 9,3994756638,35373143⟩,
  ⟨260,261,4,.progression 9,4337785528,39955578⟩,
  ⟨261,262,4,.progression 9,3181880159,30478811⟩,
  ⟨262,264,4,.progression 9,3282185246,32764275⟩,
  ⟨264,265,3,.progression 9,5170644874,53771687⟩,
  ⟨265,266,3,.progression 9,3220576239,35052069⟩,
  ⟨266,267,3,.progression 9,3700230037,42068056⟩,
  ⟨267,269,3,.progression 9,2950010316,35079962⟩,
  ⟨269,270,3,.progression 9,3968710128,49162069⟩,
  ⟨270,271,3,.progression 9,3973369338,51585992⟩,
  ⟨271,273,3,.progression 9,3818617071,51677462⟩,
  ⟨273,274,3,.progression 9,3985553921,56507508⟩,
  ⟨274,275,3,.progression 8,3662282585,54197486⟩,
  ⟨275,277,2,.progression 8,3666531618,56556980⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 61020525701 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,2,.progression 8,3650154457,58947971⟩,
  ⟨278,279,2,.progression 8,3634395191,61369055⟩,
  ⟨279,281,2,.progression 8,4005505656,70919511⟩,
  ⟨281,282,2,.geometry,3330419610,57617966⟩,
  ⟨282,283,2,.geometry,3921259380,64173497⟩,
  ⟨283,284,1,.geometry,3642686439,56549158⟩,
  ⟨284,286,1,.geometry,3720081022,54865907⟩,
  ⟨286,287,1,.geometry,4094813077,57088874⟩,
  ⟨287,288,1,.geometry,3504214898,46186369⟩,
  ⟨288,290,1,.geometry,3953891079,49408125⟩,
  ⟨290,291,1,.geometry,3129177792,37060868⟩,
  ⟨291,320,1,.geometry,4181820214,46875056⟩,
  ⟨320,322,1,.geometry,3483127286,36881891⟩,
  ⟨322,323,1,.geometry,3514018495,35268647⟩,
  ⟨323,325,1,.geometry,4173794498,39593962⟩,
  ⟨325,326,1,.geometry,4073051226,36390509⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 60821607686 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3838432995,32414338⟩,
  ⟨327,328,0,.geometry,3609891688,28882888⟩,
  ⟨328,330,0,.geometry,3662938990,27793273⟩,
  ⟨330,331,0,.geometry,3700857430,26575071⟩,
  ⟨331,332,0,.geometry,3605297661,24491878⟩,
  ⟨332,334,0,.geometry,4113036693,26472351⟩,
  ⟨334,335,0,.geometry,3829398806,23331940⟩,
  ⟨335,336,0,.geometry,3726313890,21475967⟩,
  ⟨336,340,0,.geometry,3624861776,19744158⟩,
  ⟨340,341,0,.geometry,4136408686,21323147⟩,
  ⟨341,345,0,.geometry,3970141426,19342914⟩,
  ⟨345,349,0,.geometry,3576910764,16448429⟩,
  ⟨349,352,0,.geometry,3884882568,16891329⟩,
  ⟨352,384,0,.geometry,3950116630,16231433⟩,
  ⟨384,389,0,.geometry,3625085010,14019184⟩,
  ⟨389,394,11,.geometry,4006050679,14656013⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 61210720005 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,11,.geometry,4058733802,14038913⟩,
  ⟨398,402,11,.geometry,4070174461,13332451⟩,
  ⟨402,407,11,.geometry,4002075966,12399624⟩,
  ⟨407,411,11,.geometry,3707698459,10890966⟩,
  ⟨411,418,11,.geometry,3968600991,11019192⟩,
  ⟨418,452,11,.geometry,3779694539,9940335⟩,
  ⟨452,458,11,.geometry,4183972056,10395707⟩,
  ⟨458,463,11,.geometry,3788260406,8893312⟩,
  ⟨463,470,11,.geometry,3882453363,8615510⟩,
  ⟨470,475,11,.geometry,4377787155,9167209⟩,
  ⟨475,482,11,.geometry,3955432186,7819437⟩,
  ⟨482,516,11,.geometry,4040369032,7532860⟩,
  ⟨516,522,11,.geometry,3956499471,6964702⟩,
  ⟨522,528,11,.geometry,4007425462,6655519⟩,
  ⟨528,533,11,.geometry,4432042279,6931234⟩,
  ⟨533,540,11,.geometry,3916356868,5770142⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 64277943609 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,11,.geometry,4031773972,5597413⟩,
  ⟨546,581,11,.geometry,4248534820,5551528⟩,
  ⟨581,589,11,.geometry,4280566808,5262574⟩,
  ⟨589,596,11,.geometry,4217305886,4874405⟩,
  ⟨596,604,11,.geometry,4413131218,4793509⟩,
  ⟨604,611,11,.geometry,4379881710,4473877⟩,
  ⟨611,647,11,.geometry,4245240340,4067649⟩,
  ⟨647,654,11,.geometry,4367976457,3929384⟩,
  ⟨654,662,11,.geometry,4346250364,3669956⟩,
  ⟨662,674,11,.geometry,4669237647,3694407⟩,
  ⟨674,716,10,.geometry,4517977320,3370049⟩,
  ⟨716,728,10,.geometry,4652086231,3271883⟩,
  ⟨728,769,10,.geometry,4593008910,3046949⟩,
  ⟨769,781,10,.geometry,4128528062,2586598⟩,
  ⟨781,782,10,.off,426879681,0⟩,
  ⟨782,795,10,.off,4781491613,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 66358061220 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,10,.off,4665188873,0⟩,
  ⟨837,852,10,.off,4718321346,0⟩,
  ⟨852,866,10,.off,4762750536,0⟩,
  ⟨866,910,10,.off,4780657875,0⟩,
  ⟨910,924,10,.off,4804019769,0⟩,
  ⟨924,968,10,.off,5006170971,0⟩,
  ⟨968,981,10,.off,4957471325,0⟩,
  ⟨981,1024,10,.off,5080081768,0⟩,
  ⟨1024,1037,10,.off,4968252057,0⟩,
  ⟨1037,1051,10,.off,5279146387,0⟩,
  ⟨1051,1053,10,.off,529328647,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 153488 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 153488 49551389554 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149603221042 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68376014722) (y := 81227206320) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236387613349 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86784392307) (y := 149603221042) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 123491431121 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63035827038) (y := 60455604083) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 186050842250 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62559411129) (y := 123491431121) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 422438455599 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236387613349) (y := 186050842250) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 122032327691 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 60821607686) (y := 61210720005) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 183052853392 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 61020525701) (y := 122032327691) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_153488 (atoms : Atoms) : Ideal.Paid params 45110 153488 115909450774 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 153488)
    (x := 66358061220) (y := 49551389554) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_153488 (atoms : Atoms) : Ideal.Paid params 20670 153488 180187394383 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 153488)
    (x := 64277943609) (y := 115909450774) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_153488 atoms)

private theorem M1996_153488 (atoms : Atoms) : Ideal.Paid params 1996 153488 363240247775 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 153488)
    (x := 183052853392) (y := 180187394383) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_153488 atoms)

private theorem M29_153488 (atoms : Atoms) : Ideal.Paid params 29 153488 785678703374 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 153488)
    (x := 422438455599) (y := 363240247775) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_153488 atoms)

private theorem budget : ticks 214175928867 ≤ params.sharpMainLo - ticks 785678703374 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 214175928867 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 785678703374) (amount := 214175928867)
    valid logRange (M29_153488 atoms) budget

end Ideal.G204
