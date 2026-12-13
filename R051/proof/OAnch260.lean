import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G260 and Blocks.VerifiedGroups.V260. -/
namespace Ideal.G260

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1324410000000000,1338978510000000,29,207731⟩
def heads : Array DesignQuote := #[
  ⟨1,4,12434787181454607464,4149128803637306965,6501587692377230160412120⟩,
  ⟨1,5,24090722892788692060,6572176464554106964,6039465037771985859794592⟩,
  ⟨2,5,31006960295220054940,7432494510452656177,5927918190108651028611051⟩,
  ⟨2,6,56503946282577796638,11677592336615038647,5578338337163735620169774⟩,
  ⟨2,7,91126975769932336543,17133533361870395050,5297479310011410420225501⟩,
  ⟨2,8,136400815517286064274,23901484157352509041,5089415465912105678293863⟩,
  ⟨3,8,205793764187104281068,31167863364255421370,5021796225601039203925160⟩,
  ⟨4,8,304532971126994365559,40202110354677422864,5005687424210264050747613⟩,
  ⟨5,8,413166558615388444244,48954410958269898857,5000934007406428759646042⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17917690924,656224619⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16727347200,577030944⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13949253999,412749850⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12559229173,341501821⟩,
  ⟨22,24,7,.progression 5,11963518582,313212960⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10927525316,267190203⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86612475591 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9672430448,214803756⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8677059368,177771795⟩,
  ⟨35,66,7,.progression 3,8391839416,167711333⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7633221172,141632538⟩,
  ⟨70,72,7,.progression 3,7198327793,127775294⟩,
  ⟨72,75,7,.progression 3,7001150588,121795579⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6466400021,105802822⟩,
  ⟨79,80,7,.progression 2,6154339793,96806340⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5736581675,85389438⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68170839169 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5262916773,73248731⟩,
  ⟨84,85,7,.progression 1,10012847770,134266524⟩,
  ⟨85,86,7,.progression 1,9457902667,121704190⟩,
  ⟨86,87,7,.progression 1,4520081089,56361109⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7920630354,89356636⟩,
  ⟨90,91,6,.progression 0,3729116280,40229294⟩,
  ⟨91,92,6,.progression 0,3674834614,39218211⟩,
  ⟨92,93,6,.progression 0,6814411659,68995556⟩,
  ⟨93,94,6,.progression 0,3256017572,31988585⟩,
  ⟨94,95,6,.progression 0,3137190021,30101926⟩,
  ⟨95,96,6,.progression 12,6018454094,56023274⟩,
  ⟨96,97,6,.progression 12,5685377081,50635533⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10506347472,88272685⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80876529700 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2428935184,19319603⟩,
  ⟨129,130,6,.progression 12,6801133856,51726848⟩,
  ⟨130,131,6,.progression 12,6480899659,47851911⟩,
  ⟨131,132,6,.progression 12,2047046938,14651425⟩,
  ⟨132,133,6,.progression 12,3955267088,27788019⟩,
  ⟨133,134,6,.progression 12,5669045766,38917291⟩,
  ⟨134,135,6,.progression 12,3651636280,24658985⟩,
  ⟨135,136,6,.progression 12,1758251982,11674998⟩,
  ⟨136,137,6,.progression 12,6615780342,42888527⟩,
  ⟨137,138,6,.progression 11,1561075694,9756037⟩,
  ⟨138,139,6,.progression 11,4506272783,27503773⟩,
  ⟨139,140,6,.progression 11,4319022004,25715402⟩,
  ⟨140,141,6,.progression 11,4111714627,23830549⟩,
  ⟨141,142,6,.progression 11,3936693794,22316272⟩,
  ⟨142,143,6,.progression 11,3747199269,20757451⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61999332357 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4772796312,25931020⟩,
  ⟨144,145,6,.progression 11,5678613078,30283296⟩,
  ⟨145,146,6,.progression 11,3229199037,16922884⟩,
  ⟨146,147,6,.progression 11,3118451639,16186138⟩,
  ⟨147,148,6,.progression 11,2978626161,15296233⟩,
  ⟨148,149,6,.progression 11,2838337992,14450514⟩,
  ⟨149,150,6,.progression 11,4545202995,23021447⟩,
  ⟨150,151,5,.progression 11,5195957627,26235446⟩,
  ⟨151,152,5,.progression 10,4111216730,20403018⟩,
  ⟨152,153,5,.progression 10,3948200311,19320753⟩,
  ⟨153,154,5,.progression 10,3010472586,14521363⟩,
  ⟨154,155,5,.progression 10,4301631524,20501676⟩,
  ⟨155,156,5,.progression 10,2758098428,13043470⟩,
  ⟨156,157,5,.progression 10,4577343155,21481478⟩,
  ⟨157,158,5,.progression 10,3132957080,14647389⟩,
  ⟨158,159,5,.progression 10,3611941297,16859704⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62118151781 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3441748444,16076341⟩,
  ⟨160,161,5,.progression 10,3833239045,17964612⟩,
  ⟨161,162,5,.progression 10,4703340357,22174466⟩,
  ⟨162,163,5,.progression 10,3987071585,18963021⟩,
  ⟨163,192,5,.progression 10,2866738046,13772179⟩,
  ⟨192,193,5,.progression 10,3647217067,17762150⟩,
  ⟨193,194,5,.progression 10,3492828706,17264121⟩,
  ⟨194,195,5,.progression 10,3788214022,18990749⟩,
  ⟨195,196,5,.progression 10,2398422605,12297553⟩,
  ⟨196,197,5,.progression 10,5337256496,28006727⟩,
  ⟨197,198,5,.progression 10,3279793209,17630726⟩,
  ⟨198,199,5,.progression 10,4540427597,25013886⟩,
  ⟨199,200,5,.progression 10,3329275686,18894101⟩,
  ⟨200,201,5,.progression 10,3198571911,18637647⟩,
  ⟨201,202,5,.progression 10,3365624807,20224879⟩,
  ⟨202,256,5,.progression 10,3227605228,19996319⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 58741044288 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4218199321,26991320⟩,
  ⟨257,258,5,.progression 10,2975039872,19631528⟩,
  ⟨258,260,4,.progression 10,3867010181,26546788⟩,
  ⟨260,261,4,.progression 10,4192460104,29889986⟩,
  ⟨261,262,4,.progression 10,3070339851,22734853⟩,
  ⟨262,264,4,.progression 10,3161605877,24372176⟩,
  ⟨264,265,4,.progression 10,4982449931,39904241⟩,
  ⟨265,266,4,.progression 10,3105611949,25950659⟩,
  ⟨266,267,4,.progression 10,3570712492,31080849⟩,
  ⟨267,269,4,.progression 10,2848937103,25868068⟩,
  ⟨269,270,4,.progression 10,3835501250,36194566⟩,
  ⟨270,271,4,.progression 10,3843304276,37915999⟩,
  ⟨271,273,3,.progression 10,3690851150,37932519⟩,
  ⟨273,274,3,.progression 10,3845626513,41421385⟩,
  ⟨274,275,3,.progression 10,3527684084,39750069⟩,
  ⟨275,277,3,.progression 10,3529595778,41548631⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 58772663369 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3517740156,43372820⟩,
  ⟨278,279,3,.progression 9,3506477297,45181656⟩,
  ⟨279,281,3,.progression 9,3869305940,52127068⟩,
  ⟨281,282,3,.progression 9,3220939929,45194914⟩,
  ⟨282,283,3,.progression 9,3797318224,55675020⟩,
  ⟨283,284,2,.progression 9,3530664581,54004001⟩,
  ⟨284,286,2,.geometry,3603516613,55899650⟩,
  ⟨286,287,2,.geometry,3963791595,58164499⟩,
  ⟨287,288,2,.geometry,3389678945,47056577⟩,
  ⟨288,290,2,.geometry,3821977549,50339035⟩,
  ⟨290,291,2,.geometry,3022569168,37759140⟩,
  ⟨291,320,2,.geometry,4036209124,47758239⟩,
  ⟨320,322,1,.geometry,3356303952,37576791⟩,
  ⟨322,323,1,.geometry,3380361332,35933151⟩,
  ⟨323,325,1,.geometry,4007675766,40339959⟩,
  ⟨325,326,1,.geometry,3903050477,37076150⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 58671039318 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3671009452,33025063⟩,
  ⟨327,328,1,.geometry,3453548958,29427075⟩,
  ⟨328,330,1,.geometry,3509044869,28316931⟩,
  ⟨330,331,1,.geometry,3550534722,27075775⟩,
  ⟨331,332,1,.geometry,3464103577,24953332⟩,
  ⟨332,334,1,.geometry,3957989256,26971119⟩,
  ⟨334,335,1,.geometry,3690937479,23771539⟩,
  ⟨335,336,0,.geometry,3591627327,21880597⟩,
  ⟨336,340,0,.geometry,3487655594,20116158⟩,
  ⟨340,341,0,.geometry,3972731047,21724896⟩,
  ⟨341,345,0,.geometry,3805831165,19707353⟩,
  ⟨345,349,0,.geometry,3422014959,16758332⟩,
  ⟨349,352,0,.geometry,3709212574,17209576⟩,
  ⟨352,384,0,.geometry,3763653625,16537247⟩,
  ⟨384,389,0,.geometry,3446018154,14283316⟩,
  ⟨389,394,0,.geometry,3801242575,14932143⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 58653845785 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3859636023,14303416⟩,
  ⟨398,402,0,.geometry,3878995842,13583643⟩,
  ⟨402,407,0,.geometry,3822922830,12633240⟩,
  ⟨407,411,0,.geometry,3549825564,11096157⟩,
  ⟨411,418,0,.geometry,3809079878,11226798⟩,
  ⟨418,452,0,.geometry,3636735042,10127614⟩,
  ⟨452,458,12,.geometry,4020263112,10591564⟩,
  ⟨458,463,12,.geometry,3633160125,9060863⟩,
  ⟨463,470,12,.geometry,3716289430,8777826⟩,
  ⟨470,475,12,.geometry,4181795925,9339918⟩,
  ⟨475,482,12,.geometry,3770386093,7966753⟩,
  ⟨482,516,12,.geometry,3842836248,7674775⟩,
  ⟨516,522,12,.geometry,3754671242,7095912⟩,
  ⟨522,528,12,.geometry,3794161307,6780903⟩,
  ⟨528,533,12,.geometry,4185829231,7061810⟩,
  ⟨533,540,12,.geometry,3689497257,5878844⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 61299285185 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3788476306,5702859⟩,
  ⟨546,581,12,.geometry,3981451919,5656108⟩,
  ⟨581,589,12,.geometry,4000396034,5361708⟩,
  ⟨589,596,12,.geometry,3930012276,4966225⟩,
  ⟨596,604,12,.geometry,4100419539,4883804⟩,
  ⟨604,611,12,.geometry,4057469845,4558149⟩,
  ⟨611,647,12,.geometry,3920381698,4144267⟩,
  ⟨647,654,12,.geometry,4021002858,4003396⟩,
  ⟨654,662,12,.geometry,3988128970,3739079⟩,
  ⟨662,674,12,.geometry,4270124479,3763988⟩,
  ⟨674,716,12,.geometry,4145303171,3433518⟩,
  ⟨716,728,12,.geometry,4285349601,3333501⟩,
  ⟨728,769,12,.geometry,4248023064,3104328⟩,
  ⟨769,782,12,.geometry,4231337273,2900297⟩,
  ⟨782,795,12,.geometry,4460035054,2867630⟩,
  ⟨795,837,12,.geometry,4370545514,2635548⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 65863512006 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,11,.geometry,4417293676,2508489⟩,
  ⟨852,866,11,.geometry,4446331533,2380823⟩,
  ⟨866,899,11,.geometry,1373244312,707025⟩,
  ⟨899,910,11,.off,3076012944,0⟩,
  ⟨910,924,11,.off,4458653996,0⟩,
  ⟨924,968,11,.off,4632161204,0⟩,
  ⟨968,981,11,.off,4572645402,0⟩,
  ⟨981,1024,11,.off,4670599537,0⟩,
  ⟨1024,1037,11,.off,4552875261,0⟩,
  ⟨1037,1051,11,.off,4821302252,0⟩,
  ⟨1051,1097,11,.off,4661306692,0⟩,
  ⟨1097,1155,11,.off,4674068896,0⟩,
  ⟨1155,1182,11,.off,4881459247,0⟩,
  ⟨1182,1238,11,.off,4886674604,0⟩,
  ⟨1238,1291,11,.off,4974205621,0⟩,
  ⟨1291,1345,11,.off,4945469075,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 70049900589 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1354,11,.off,1576762557,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 207731 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 207731 1576762557 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149047368869 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68170839169) (y := 80876529700) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235659844460 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86612475591) (y := 149047368869) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 120859196069 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62118151781) (y := 58741044288) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 182858528426 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61999332357) (y := 120859196069) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 418518372886 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235659844460) (y := 182858528426) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 117324885103 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 58671039318) (y := 58653845785) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 176097548472 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 58772663369) (y := 117324885103) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 127162797191 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 61299285185) (y := 65863512006) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_207731 (atoms : Atoms) : Ideal.Paid params 98458 207731 71626663146 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 207731)
    (x := 70049900589) (y := 1576762557) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_207731 (atoms : Atoms) : Ideal.Paid params 20670 207731 198789460337 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 207731)
    (x := 127162797191) (y := 71626663146) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_207731 atoms)

private theorem M1996_207731 (atoms : Atoms) : Ideal.Paid params 1996 207731 374887008809 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 207731)
    (x := 176097548472) (y := 198789460337) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_207731 atoms)

private theorem M29_207731 (atoms : Atoms) : Ideal.Paid params 29 207731 793405381695 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 207731)
    (x := 418518372886) (y := 374887008809) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_207731 atoms)

private theorem budget : ticks 206489264841 ≤ params.sharpMainLo - ticks 793405381695 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 206489264841 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 793405381695) (amount := 206489264841)
    valid logRange (M29_207731 atoms) budget

end Ideal.G260
