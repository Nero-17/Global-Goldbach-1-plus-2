import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G091 and Blocks.VerifiedGroups.V091. -/
namespace Ideal.G091

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨82720992436070,85450785186460,23,67536⟩
def heads : Array DesignQuote := #[
  ⟨1,4,47494193130136663179,15847358873575030617,6206062098660092583166693⟩,
  ⟨1,5,92013570875038132321,25102050079271734849,5764944939686703649559256⟩,
  ⟨1,6,157668263177663230848,37549089824461571889,5491148082392876035596020⟩,
  ⟨2,5,118429799532235931351,28387985383766295003,5658468384072437355240220⟩,
  ⟨2,6,215814466213509352546,44601892420263582726,5324778464245584950722526⟩,
  ⟨2,7,348055715702038990226,65440545427248071805,5056685708145378745383523⟩,
  ⟨3,7,500200090962003438912,81632788860735769864,5010894451341029103927866⟩,
  ⟨4,7,681563134419623380436,98461075678585020442,5001783734156772687375270⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22833006046,1074255589⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17963640309,700834661⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16773453122,622730544⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13996565909,453102973⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74417589153 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 3,12606815636,377693878⟩,
  ⟨22,24,6,.progression 3,12010695992,346259875⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,10974017248,294970435⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9718144274,238121073⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8722206558,197963648⟩,
  ⟨35,66,6,.progression 1,8436839340,187311799⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7677839453,158417019⟩,
  ⟨70,72,6,.progression 0,7242741806,143034143⟩,
  ⟨72,75,6,.progression 0,7045482839,136397953⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86514952969 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6510517275,119274722⟩,
  ⟨79,80,6,.progression 0,6198345736,109937585⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5780458083,97704328⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5306669576,83977943⟩,
  ⟨84,85,6,.progression 11,10100250163,154132821⟩,
  ⟨85,86,6,.progression 11,9545213095,139939316⟩,
  ⟨86,87,6,.progression 11,4563712498,64897301⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,8011146992,105025049⟩,
  ⟨90,91,6,.progression 11,3775187089,47889311⟩,
  ⟨91,92,6,.progression 11,3721103567,46839995⟩,
  ⟨92,93,6,.progression 11,6908892309,83893684⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71475008438 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3303822611,39351258⟩,
  ⟨94,95,6,.progression 11,3185448012,37402911⟩,
  ⟨95,96,6,.progression 10,6115962739,70003900⟩,
  ⟨96,97,6,.progression 10,5784197928,63897405⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10707142769,113087769⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2478036789,25168517⟩,
  ⟨129,130,5,.progression 10,6945789218,68485932⟩,
  ⟨130,131,5,.progression 10,6623838438,64130458⟩,
  ⟨131,132,5,.progression 10,2094095567,19919594⟩,
  ⟨132,133,5,.progression 10,4048644832,38143941⟩,
  ⟨133,134,5,.progression 10,5807761044,54127808⟩,
  ⟨134,135,5,.progression 10,3743469043,34651981⟩,
  ⟨135,136,5,.progression 10,1803832175,16598056⟩,
  ⟨136,137,5,.progression 10,6796065706,62167989⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 70145244390 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1605705589,14493381⟩,
  ⟨138,139,5,.progression 9,4639343039,41279322⟩,
  ⟨139,140,5,.progression 9,4451243147,39052531⟩,
  ⟨140,141,5,.progression 9,4243018645,36710807⟩,
  ⟨141,142,5,.progression 9,4067245808,34834219⟩,
  ⟨142,143,5,.progression 9,3876960752,32907779⟩,
  ⟨143,144,5,.progression 9,4944911078,41726664⟩,
  ⟨144,145,5,.progression 9,5892639729,49543054⟩,
  ⟨145,146,5,.progression 9,3356952179,28201413⟩,
  ⟨146,147,5,.progression 9,3245811966,27304857⟩,
  ⟨147,148,5,.progression 9,3105508346,26226230⟩,
  ⟨148,149,5,.progression 9,2964765598,25206786⟩,
  ⟨149,150,5,.progression 9,4755347944,40737482⟩,
  ⟨150,151,5,.progression 9,5450214549,47229148⟩,
  ⟨151,152,5,.progression 9,4325633809,38050644⟩,
  ⟨152,153,5,.progression 9,4164550129,37136136⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 65650492760 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3185345312,28928972⟩,
  ⟨154,155,5,.progression 9,4566594889,42342752⟩,
  ⟨155,156,5,.progression 9,2936131324,27724495⟩,
  ⟨156,157,5,.progression 9,4892137568,47453764⟩,
  ⟨157,158,5,.progression 9,3359630798,33357142⟩,
  ⟨158,159,5,.progression 9,3885962609,39486736⟩,
  ⟨159,160,5,.progression 9,3718148245,38911432⟩,
  ⟨160,161,4,.progression 9,4156133108,44835658⟩,
  ⟨161,162,4,.progression 9,5108961361,57016936⟩,
  ⟨162,163,4,.progression 9,4339465028,50196212⟩,
  ⟨163,192,4,.progression 9,3125853037,37370217⟩,
  ⟨192,193,4,.progression 9,3985400256,49480558⟩,
  ⟨193,194,4,.progression 9,3824607501,49215390⟩,
  ⟨194,195,4,.progression 9,4155636470,55156140⟩,
  ⟨195,196,4,.progression 9,2638158304,36613985⟩,
  ⟨196,197,4,.progression 9,5886086266,85184467⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 64487526932 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,2,.progression 9,3625696404,54655570⟩,
  ⟨198,199,3,.progression 9,5022300454,78857743⟩,
  ⟨199,200,3,.progression 9,3681778262,60627098⟩,
  ⟨200,201,3,.progression 9,3536541711,60633637⟩,
  ⟨201,202,3,.progression 9,3720406045,66741059⟩,
  ⟨202,256,3,.progression 9,3567048924,66815151⟩,
  ⟨256,257,3,.progression 9,4660738229,91254387⟩,
  ⟨257,258,1,.progression 9,3284559769,67040529⟩,
  ⟨258,260,1,.progression 9,4272245980,91651463⟩,
  ⟨260,261,1,.progression 8,4635487482,103992456⟩,
  ⟨261,262,1,.progression 8,3397558814,79524515⟩,
  ⟨262,264,1,.progression 8,3501661516,85691665⟩,
  ⟨264,265,1,.progression 8,5523134679,140922898⟩,
  ⟨265,266,1,.progression 8,3446038601,92052929⟩,
  ⟨266,267,1,.geometry,3966023195,104142609⟩,
  ⟨267,269,1,.geometry,3167669383,78558731⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 64332051888 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.geometry,4268837025,100500366⟩,
  ⟨270,271,1,.geometry,4282581504,94956389⟩,
  ⟨271,273,1,.geometry,4123498806,86690900⟩,
  ⟨273,274,0,.geometry,4298058630,85395827⟩,
  ⟨274,275,0,.geometry,3943839718,74218541⟩,
  ⟨275,277,0,.geometry,3947124964,70467539⟩,
  ⟨277,278,0,.geometry,3935140213,66426689⟩,
  ⟨278,279,0,.geometry,3923830941,62728327⟩,
  ⟨279,281,0,.geometry,4331430356,65345892⟩,
  ⟨281,282,0,.geometry,3606887865,51608309⟩,
  ⟨282,283,0,.geometry,4254005277,57480090⟩,
  ⟨283,284,0,.geometry,3959069435,50650986⟩,
  ⟨284,286,0,.geometry,4053526727,49143305⟩,
  ⟨286,287,0,.geometry,4474826580,51134416⟩,
  ⟨287,288,0,.geometry,3840942540,41369063⟩,
  ⟨288,290,0,.geometry,4346628482,44254790⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 66642600492 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3450548277,33195372⟩,
  ⟨291,320,11,.geometry,4617588442,41985932⟩,
  ⟨320,322,11,.geometry,3841433237,33035070⟩,
  ⟨322,323,11,.geometry,3870950214,31590094⟩,
  ⟨323,325,11,.geometry,4591881241,35464279⟩,
  ⟨325,326,11,.geometry,4474782596,32594956⟩,
  ⟨326,327,11,.geometry,4211309672,29033507⟩,
  ⟨327,328,11,.geometry,3964339826,25870394⟩,
  ⟨328,330,11,.geometry,4030683774,24894432⟩,
  ⟨330,331,11,.geometry,4081226374,23803294⟩,
  ⟨331,332,11,.geometry,3984820182,21937384⟩,
  ⟨332,334,11,.geometry,4556343028,23711302⟩,
  ⟨334,335,11,.geometry,4252252616,20898441⟩,
  ⟨335,336,11,.geometry,4148122197,19236051⟩,
  ⟨336,340,11,.geometry,4045754389,17684875⟩,
  ⟨340,341,11,.geometry,4628853741,19099186⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 67184924375 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4455135647,17325496⟩,
  ⟨345,349,11,.geometry,4025620528,14732906⟩,
  ⟨349,352,11,.geometry,4384981013,15129622⟩,
  ⟨352,384,11,.geometry,4472075607,14538560⟩,
  ⟨384,389,11,.geometry,4117749287,12557050⟩,
  ⟨389,394,11,.geometry,4566436289,13127471⟩,
  ⟨394,398,11,.geometry,4664136046,12574742⟩,
  ⟨398,402,11,.geometry,4715307838,11941972⟩,
  ⟨402,407,11,.geometry,4676029084,11106444⟩,
  ⟨407,411,11,.geometry,4368472497,9755138⟩,
  ⟨411,418,11,.geometry,4718406172,9870004⟩,
  ⟨418,452,10,.geometry,4525019528,8903673⟩,
  ⟨452,458,10,.geometry,5019528529,9311571⟩,
  ⟨458,463,10,.geometry,4554614222,7965870⟩,
  ⟨463,470,10,.geometry,4678173353,7717054⟩,
  ⟨470,475,10,.geometry,5287386924,8211237⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 73413841374 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4788699888,7004030⟩,
  ⟨482,516,10,.geometry,4903757594,6747354⟩,
  ⟨516,522,10,.geometry,4814040883,6238460⟩,
  ⟨522,528,10,.geometry,4888732228,5961535⟩,
  ⟨528,533,10,.geometry,5421657328,6208523⟩,
  ⟨533,536,10,.geometry,2371111781,2587922⟩,
  ⟨536,540,10,.off,2432030460,0⟩,
  ⟨540,546,10,.off,4959929794,0⟩,
  ⟨546,581,10,.off,5242088272,0⟩,
  ⟨581,589,10,.off,5297664271,0⟩,
  ⟨589,596,10,.off,5235721119,0⟩,
  ⟨596,604,10,.off,5496390234,0⟩,
  ⟨604,611,10,.off,5472525923,0⟩,
  ⟨611,647,10,.off,5322305885,0⟩,
  ⟨647,654,10,.off,5494748642,0⟩,
  ⟨654,656,10,.off,1624084830,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 67536 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 67536 73800236956 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 160932542122 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74417589153) (y := 86514952969) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 135795737150 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 70145244390) (y := 65650492760) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 207270745588 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 71475008438) (y := 135795737150) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 368203287710 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 160932542122) (y := 207270745588) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 130974652380 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 64332051888) (y := 66642600492) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 195462179312 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 64487526932) (y := 130974652380) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_67536 (atoms : Atoms) : Ideal.Paid params 15427 67536 147214078330 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 67536)
    (x := 73413841374) (y := 73800236956) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_67536 (atoms : Atoms) : Ideal.Paid params 7073 67536 214399002705 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 67536)
    (x := 67184924375) (y := 147214078330) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_67536 atoms)

private theorem M689_67536 (atoms : Atoms) : Ideal.Paid params 689 67536 409861182017 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 67536)
    (x := 195462179312) (y := 214399002705) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_67536 atoms)

private theorem M23_67536 (atoms : Atoms) : Ideal.Paid params 23 67536 778064469727 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 67536)
    (x := 368203287710) (y := 409861182017) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_67536 atoms)

private theorem budget : ticks 221748626774 ≤ params.sharpMainLo - ticks 778064469727 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 221748626774 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 778064469727) (amount := 221748626774)
    valid logRange (M23_67536 atoms) budget

end Ideal.G091
