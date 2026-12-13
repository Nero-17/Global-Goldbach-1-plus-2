import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G090 and Blocks.VerifiedGroups.V090. -/
namespace Ideal.G090

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨80078405068800,82720992436070,23,67536⟩
def heads : Array DesignQuote := #[
  ⟨1,4,48271495340152802821,16106719130792449944,6206062123088196236687382⟩,
  ⟨1,5,93519488226716109973,25512874003761794071,5764944962378496013981662⟩,
  ⟨1,6,160248701755260512335,38163623872238541172,5491148104006957944716042⟩,
  ⟨2,5,120368050085758547997,28852587419332931986,5658468406345120098156143⟩,
  ⟨2,6,219346537310634443975,45331853695375010447,5324778485204808076238669⟩,
  ⟨2,7,353752079362953784654,66511555229566657223,5056685728049343716749416⟩,
  ⟨3,7,508386480131277751334,82968803352816204447,5010894471064751991044691⟩,
  ⟨4,7,692717746518811619790,100072504442054468768,5001783753844634260151883⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22834603892,1075481594⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17965279077,702112701⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16775103566,624023490⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13998247136,453976026⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74428827482 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 3,12608118099,378228486⟩,
  ⟨22,24,6,.progression 3,12012005252,346799058⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,10975339164,295433954⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9719483211,238594762⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8723560623,198446394⟩,
  ⟨35,66,6,.progression 0,8438198227,187664745⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7679211490,158711228⟩,
  ⟨70,72,6,.progression 0,7244121851,143331414⟩,
  ⟨72,75,6,.progression 0,7046866865,136696714⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86530811537 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6511912314,119577670⟩,
  ⟨79,80,6,.progression 0,6199747659,110243153⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5781869851,97873023⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5308093257,84149321⟩,
  ⟨84,85,6,.progression 11,10103111416,154478710⟩,
  ⟨85,86,6,.progression 11,9548090011,140288751⟩,
  ⟨86,87,6,.progression 11,4565157200,65073428⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,8014072944,105385549⟩,
  ⟨90,91,6,.progression 11,3776658276,48071426⟩,
  ⟨91,92,6,.progression 11,3722576876,47022575⟩,
  ⟨92,93,6,.progression 11,6911859568,84263542⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71499576520 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3305312492,39537602⟩,
  ⟨94,95,6,.progression 10,3186943049,37566458⟩,
  ⟨95,96,6,.progression 10,6118964367,70212596⟩,
  ⟨96,97,6,.progression 10,5787215130,64108225⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10711668921,113515364⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2479177005,25276886⟩,
  ⟨129,130,5,.progression 10,6949232659,68814928⟩,
  ⟨130,131,5,.progression 10,6627297862,64462172⟩,
  ⟨131,132,5,.progression 10,2095254659,20031178⟩,
  ⟨132,133,5,.progression 10,4050970719,38368416⟩,
  ⟨133,134,5,.progression 10,5811265026,54467099⟩,
  ⟨134,135,5,.progression 10,3745812682,34879474⟩,
  ⟨135,136,5,.progression 10,1805008184,16712514⟩,
  ⟨136,137,5,.progression 10,6800796892,62630457⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 70185503016 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1606894794,14566258⟩,
  ⟨138,139,5,.progression 9,4642923545,41499415⟩,
  ⟨139,140,5,.progression 9,4454837862,39274237⟩,
  ⟨140,141,5,.progression 9,4246629811,36934384⟩,
  ⟨141,142,5,.progression 9,4070871565,35059454⟩,
  ⟨142,143,5,.progression 9,3880603050,33134896⟩,
  ⟨143,144,5,.progression 9,4949787980,42031819⟩,
  ⟨144,145,5,.progression 9,5898763523,49927647⟩,
  ⟨145,146,5,.progression 9,3360644494,28434224⟩,
  ⟨146,147,5,.progression 9,3249516125,27539014⟩,
  ⟨147,148,5,.progression 9,3109228018,26462152⟩,
  ⟨148,149,5,.progression 9,2968501625,25444571⟩,
  ⟨149,150,5,.progression 9,4761597301,41136367⟩,
  ⟨150,151,5,.progression 9,5457746410,47711529⟩,
  ⟨151,152,5,.progression 9,4331939375,38455935⟩,
  ⟨152,153,5,.progression 9,4170878412,37544014⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 65726519806 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3190429530,29257735⟩,
  ⟨154,155,5,.progression 9,4574254033,42839639⟩,
  ⟨155,156,5,.progression 9,2941255028,28057758⟩,
  ⟨156,157,5,.progression 9,4901146008,48041762⟩,
  ⟨157,158,5,.progression 9,3366089602,33779900⟩,
  ⟨158,159,5,.progression 9,3893740496,39997160⟩,
  ⟨159,160,5,.progression 9,3725959114,39425619⟩,
  ⟨160,161,4,.progression 9,4162124040,45439778⟩,
  ⟨161,162,4,.progression 9,5116696837,57799161⟩,
  ⟨162,163,4,.progression 9,4346370735,50896501⟩,
  ⟨163,192,4,.progression 9,3131052220,37898765⟩,
  ⟨192,193,4,.progression 9,3992362083,50190243⟩,
  ⟨193,194,4,.progression 9,3831596723,49929661⟩,
  ⟨194,195,4,.progression 9,4163525496,55964073⟩,
  ⟨195,196,4,.progression 9,2643442355,37156745⟩,
  ⟨196,197,4,.progression 9,5898468875,86459813⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 64611647488 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,2,.progression 9,3632071609,55480907⟩,
  ⟨198,199,3,.progression 9,5029274419,80057378⟩,
  ⟨199,200,3,.progression 9,3687167617,61556415⟩,
  ⟨200,201,3,.progression 9,3541951901,61568438⟩,
  ⟨201,202,3,.progression 9,3726382780,67776060⟩,
  ⟨202,256,3,.progression 9,3573049879,67856529⟩,
  ⟨256,257,1,.progression 9,4668771003,92683321⟩,
  ⟨257,258,1,.progression 9,3289679363,68094423⟩,
  ⟨258,260,1,.progression 9,4279259905,93098320⟩,
  ⟨260,261,1,.progression 8,4643470936,105585243⟩,
  ⟨261,262,1,.progression 8,3403689531,80750190⟩,
  ⟨262,264,1,.progression 8,3508292690,87020220⟩,
  ⟨264,265,1,.progression 8,5534073011,143118709⟩,
  ⟨265,266,1,.progression 8,3453203891,93494393⟩,
  ⟨266,267,1,.geometry,3974657592,104037207⟩,
  ⟨267,269,1,.geometry,3174895462,78479222⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 64460548564 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.geometry,4278992521,100398650⟩,
  ⟨270,271,1,.geometry,4293267350,94860285⟩,
  ⟨271,273,0,.geometry,4130295374,86603161⟩,
  ⟨273,274,0,.geometry,4305062124,85309399⟩,
  ⟨274,275,0,.geometry,3950580603,74143425⟩,
  ⟨275,277,0,.geometry,3954188366,70396220⟩,
  ⟨277,278,0,.geometry,3942530358,66359459⟩,
  ⟨278,279,0,.geometry,3931549284,62664841⟩,
  ⟨279,281,0,.geometry,4340375954,65279756⟩,
  ⟨281,282,0,.geometry,3614672095,51556077⟩,
  ⟨282,283,0,.geometry,4263627375,57421916⟩,
  ⟨283,284,0,.geometry,3968428977,50599724⟩,
  ⟨284,286,0,.geometry,4063529848,49093568⟩,
  ⟨286,287,0,.geometry,4486395335,51082665⟩,
  ⟨287,288,0,.geometry,3851337978,41327195⟩,
  ⟨288,290,0,.geometry,4358907793,44210001⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 66785047677 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3460719487,33161776⟩,
  ⟨291,320,11,.geometry,4625353574,41943440⟩,
  ⟨320,322,11,.geometry,3848216189,33001637⟩,
  ⟨322,323,11,.geometry,3878102422,31558123⟩,
  ⟨323,325,11,.geometry,4600775373,35428388⟩,
  ⟨325,326,11,.geometry,4483889781,32561968⟩,
  ⟨326,327,11,.geometry,4220283547,29004124⟩,
  ⟨327,328,11,.geometry,3973178628,25844213⟩,
  ⟨328,330,11,.geometry,4040082077,24869239⟩,
  ⟨330,331,11,.geometry,4091190002,23779205⟩,
  ⟨331,332,11,.geometry,3995002623,21915183⟩,
  ⟨332,334,11,.geometry,4568507336,23687307⟩,
  ⟨334,335,11,.geometry,4264114068,20877292⟩,
  ⟨335,336,11,.geometry,4160211598,19216585⟩,
  ⟨336,340,11,.geometry,4058073747,17666979⟩,
  ⟨340,341,11,.geometry,4643554256,19079859⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 67344850026 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4469897402,17307964⟩,
  ⟨345,349,11,.geometry,4039540691,14717998⟩,
  ⟨349,352,11,.geometry,4400772674,15114313⟩,
  ⟨352,384,11,.geometry,4488842310,14523850⟩,
  ⟨384,389,11,.geometry,4133855826,12544344⟩,
  ⟨389,394,11,.geometry,4584994446,13114188⟩,
  ⟨394,398,11,.geometry,4683879242,12562020⟩,
  ⟨398,402,11,.geometry,4736057108,11929890⟩,
  ⟨402,407,11,.geometry,4697421330,11095208⟩,
  ⟨407,411,11,.geometry,4389200882,9745269⟩,
  ⟨411,418,11,.geometry,4741656298,9860020⟩,
  ⟨418,452,10,.geometry,4537810985,8894667⟩,
  ⟨452,458,10,.geometry,5034360423,9302152⟩,
  ⟨458,463,10,.geometry,4568670943,7957813⟩,
  ⟨463,470,10,.geometry,4693237765,7709249⟩,
  ⟨470,475,10,.geometry,5305161460,8202933⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 73689941663 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4805487330,6996947⟩,
  ⟨482,516,10,.geometry,4921683749,6740532⟩,
  ⟨516,522,10,.geometry,4832362691,6232153⟩,
  ⟨522,528,10,.geometry,4908098342,5955509⟩,
  ⟨528,533,10,.geometry,5444022707,6202248⟩,
  ⟨533,535,10,.geometry,1183145420,1294932⟩,
  ⟨535,540,10,.off,3640829989,0⟩,
  ⟨540,546,10,.off,4982044196,0⟩,
  ⟨546,581,10,.off,5266372180,0⟩,
  ⟨581,589,10,.off,5323146020,0⟩,
  ⟨589,596,10,.off,5261858726,0⟩,
  ⟨596,604,10,.off,5524849002,0⟩,
  ⟨604,611,10,.off,5501876161,0⟩,
  ⟨611,647,10,.off,5351887834,0⟩,
  ⟨647,654,10,.off,5526353700,0⟩,
  ⟨654,656,10,.off,1633635593,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 67536 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 67536 74141075961 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 160959639019 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74428827482) (y := 86530811537) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 135912022822 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 70185503016) (y := 65726519806) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 207411599342 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 71499576520) (y := 135912022822) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 368371238361 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 160959639019) (y := 207411599342) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 131245596241 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 64460548564) (y := 66785047677) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 195857243729 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 64611647488) (y := 131245596241) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_67536 (atoms : Atoms) : Ideal.Paid params 15427 67536 147831017624 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 67536)
    (x := 73689941663) (y := 74141075961) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_67536 (atoms : Atoms) : Ideal.Paid params 7073 67536 215175867650 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 67536)
    (x := 67344850026) (y := 147831017624) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_67536 atoms)

private theorem M689_67536 (atoms : Atoms) : Ideal.Paid params 689 67536 411033111379 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 67536)
    (x := 195857243729) (y := 215175867650) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_67536 atoms)

private theorem M23_67536 (atoms : Atoms) : Ideal.Paid params 23 67536 779404349740 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 67536)
    (x := 368371238361) (y := 411033111379) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_67536 atoms)

private theorem budget : ticks 220405712093 ≤ params.sharpMainLo - ticks 779404349740 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 220405712093 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 779404349740) (amount := 220405712093)
    valid logRange (M23_67536 atoms) budget

end Ideal.G090
