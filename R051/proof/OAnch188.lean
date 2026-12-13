import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G188 and Blocks.VerifiedGroups.V188. -/
namespace Ideal.G188

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨564515000000000,571853695000000,29,153488⟩
def heads : Array DesignQuote := #[
  ⟨1,4,19046371226614901272,6355217286135769809,6501587900159911869846591⟩,
  ⟨1,5,36899773550989972173,10066597459797735117,6039465230785800486940828⟩,
  ⟨2,5,47493373125977539076,11384345925951871114,5927918379557566704860127⟩,
  ⟨2,6,86547115407969386560,17886558887505151346,5578338515440512619946501⟩,
  ⟨2,7,139579224867638315332,26243419413368722669,5297479479312281132921878⟩,
  ⟨2,8,208925188789754049967,36609884260027194716,5089415628563513899787583⟩,
  ⟨3,8,315214364178970476072,47739791507747252171,5021796386091420342224863⟩,
  ⟨4,8,466453192445887288721,61577540432393268891,5005687584185827868960368⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,7,.progression 5,17944095422,671882833⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16752711394,592866027⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13972950555,429052628⟩,
  ⟨18,19,8,.geometry,0,0⟩,
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12583161708,356224281⟩,
  ⟨22,24,7,.progression 4,11987559873,326792364⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10951769119,278974488⟩,
  ⟨27,28,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86848040692 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,7,.progression 3,9696946625,225128822⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,7,.progression 3,8701817612,186130093⟩,
  ⟨35,66,7,.progression 3,8416674823,175778668⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,7,.progression 2,7658267003,148397558⟩,
  ⟨70,72,7,.progression 2,7223501752,133659817⟩,
  ⟨72,75,7,.progression 1,7026388243,127240601⟩,
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 1,6491375931,110490572⟩,
  ⟨79,80,6,.progression 1,6178349631,101349993⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 1,5759301710,89790189⟩,
  ⟨82,83,8,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68450589643 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,6,.progression 0,5284178560,77509451⟩,
  ⟨84,85,6,.progression 0,10053797528,141837365⟩,
  ⟨85,86,6,.progression 0,9497153404,128297134⟩,
  ⟨86,87,6,.progression 0,4539068914,59307321⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7958499061,94951058⟩,
  ⟨90,91,6,.progression 11,3748152480,42974805⟩,
  ⟨91,92,6,.progression 11,3693897148,41857139⟩,
  ⟨92,93,6,.progression 11,6852792756,73276302⟩,
  ⟨93,94,6,.progression 11,3275285675,33863052⟩,
  ⟨94,95,6,.progression 11,3156522066,31775921⟩,
  ⟨95,96,6,.progression 11,6057261513,59235353⟩,
  ⟨96,97,6,.progression 11,5724377691,53877726⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 11,10584893018,94841503⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81359483944 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 11,2448705861,20982652⟩,
  ⟨129,130,6,.progression 11,6860798567,56771107⟩,
  ⟨130,131,6,.progression 11,6540811691,52934714⟩,
  ⟨131,132,6,.progression 11,2067109681,16360056⟩,
  ⟨132,133,6,.progression 10,3995511788,31091771⟩,
  ⟨133,134,6,.progression 10,5729647266,43300660⟩,
  ⟨134,135,6,.progression 10,3692155673,27314326⟩,
  ⟨135,136,6,.progression 10,1778576509,12866436⟩,
  ⟨136,137,6,.progression 10,6697498538,46857268⟩,
  ⟨137,138,6,.progression 10,1581604398,10748760⟩,
  ⟨138,139,6,.progression 10,4568058388,30500604⟩,
  ⟨139,140,6,.progression 10,4381027468,28732823⟩,
  ⟨140,141,6,.progression 10,4173974660,26871842⟩,
  ⟨141,142,5,.progression 10,3998798906,25378720⟩,
  ⟨142,143,5,.progression 10,3806830373,23843911⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62775665417 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,5,.progression 10,4849391552,30076056⟩,
  ⟨144,145,5,.progression 10,5770617221,35504771⟩,
  ⟨145,146,5,.progression 10,3282089732,20081983⟩,
  ⟨146,147,5,.progression 9,3169906640,19354072⟩,
  ⟨147,148,5,.progression 9,3028271136,18154300⟩,
  ⟨148,149,5,.progression 9,2886170660,17012719⟩,
  ⟨149,150,5,.progression 9,4622534391,26918238⟩,
  ⟨150,151,5,.progression 9,5288288626,30420309⟩,
  ⟨151,152,5,.progression 9,4188503523,23850376⟩,
  ⟨152,153,5,.progression 9,4025756670,22790116⟩,
  ⟨153,154,5,.progression 9,3072773870,17317786⟩,
  ⟨154,155,5,.progression 9,4395472856,24728133⟩,
  ⟨155,156,5,.progression 9,2820868249,15878170⟩,
  ⟨156,157,5,.progression 9,4687688217,26482916⟩,
  ⟨157,158,5,.progression 9,3212062190,18243314⟩,
  ⟨158,159,5,.progression 9,3707191620,21201304⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 63375601716 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 9,3537390135,20449946⟩,
  ⟨160,161,5,.progression 9,3945261645,23103184⟩,
  ⟨161,162,5,.progression 9,4847941319,28827976⟩,
  ⟨162,163,5,.progression 9,4116123357,24919590⟩,
  ⟨163,192,5,.progression 9,2963873375,18267943⟩,
  ⟨192,193,5,.progression 9,3777245881,23798641⟩,
  ⟨193,194,5,.progression 9,3623334451,23339627⟩,
  ⟨194,195,5,.progression 9,3935488279,25862923⟩,
  ⟨195,196,5,.progression 9,2497035467,16914205⟩,
  ⟨196,197,4,.progression 9,5566001806,38854662⟩,
  ⟨197,198,4,.progression 9,3420719413,24650934⟩,
  ⟨198,199,4,.progression 9,4736015385,35217835⟩,
  ⟨199,200,4,.progression 9,3473122113,26798758⟩,
  ⟨200,201,4,.progression 9,3337136149,26588950⟩,
  ⟨201,202,4,.progression 9,3511873552,29028478⟩,
  ⟨202,256,4,.progression 9,3368282649,28854159⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 61072322787 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,4,.progression 9,4402646508,39145662⟩,
  ⟨257,258,4,.progression 9,3105531618,28595821⟩,
  ⟨258,260,4,.progression 9,4045129988,38853575⟩,
  ⟨260,261,4,.progression 9,4395090666,43924671⟩,
  ⟨261,262,3,.progression 9,3219309094,33532430⟩,
  ⟨262,264,3,.progression 9,3314340399,36073470⟩,
  ⟨264,265,3,.progression 9,5222134794,59239938⟩,
  ⟨265,266,3,.progression 9,3254291665,38640962⟩,
  ⟨266,267,3,.progression 9,3740842628,46400562⟩,
  ⟨267,269,3,.progression 9,2983985568,38712421⟩,
  ⟨269,270,3,.progression 9,4016442111,54275451⟩,
  ⟨270,271,3,.progression 9,4023574112,56976382⟩,
  ⟨271,273,3,.progression 9,3868998094,57097406⟩,
  ⟨273,274,2,.progression 8,4036191950,62336871⟩,
  ⟨274,275,2,.progression 8,3700310722,59745383⟩,
  ⟨275,277,2,.progression 8,3700119611,62379513⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 61784870046 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,2,.progression 8,3685281717,65049941⟩,
  ⟨278,279,2,.progression 8,3671067986,67752115⟩,
  ⟨279,281,2,.geometry,4047991995,72514241⟩,
  ⟨281,282,1,.geometry,3366832135,57269663⟩,
  ⟨282,283,1,.geometry,3962667680,63785566⟩,
  ⟨283,284,1,.geometry,3680397396,56207317⟩,
  ⟨284,286,1,.geometry,3760376355,54534241⟩,
  ⟨286,287,1,.geometry,4141404318,56743770⟩,
  ⟨287,288,1,.geometry,3546071156,45907171⟩,
  ⟨288,290,1,.geometry,4003321902,49109452⟩,
  ⟨290,291,1,.geometry,3170113597,36836834⟩,
  ⟨291,320,1,.geometry,4239103437,46591696⟩,
  ⟨320,322,1,.geometry,3533136625,36658940⟩,
  ⟨322,323,1,.geometry,3566722568,35055448⟩,
  ⟨323,325,1,.geometry,4239298909,39354616⟩,
  ⟨325,326,0,.geometry,4130351957,36170529⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 61563681273 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3881720955,32218394⟩,
  ⟨327,328,0,.geometry,3648794436,28708291⟩,
  ⟨328,330,0,.geometry,3704291324,27625264⟩,
  ⟨330,331,0,.geometry,3744683076,26414425⟩,
  ⟨331,332,0,.geometry,3650071459,24343825⟩,
  ⟨332,334,0,.geometry,4166508648,26312327⟩,
  ⟨334,335,0,.geometry,3881523429,23190900⟩,
  ⟨335,336,0,.geometry,3779423877,21346146⟩,
  ⟨336,340,0,.geometry,3678965307,19624806⟩,
  ⟨340,341,0,.geometry,4200950517,21194251⟩,
  ⟨341,345,0,.geometry,4034932714,19225988⟩,
  ⟨345,349,0,.geometry,3637989717,16349000⟩,
  ⟨349,352,0,.geometry,3954153258,16789223⟩,
  ⟨352,384,11,.geometry,4022614985,16133316⟩,
  ⟨384,389,11,.geometry,3677497667,13934440⟩,
  ⟨389,394,11,.geometry,4050692523,14567420⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 62062791908 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,11,.geometry,4106226271,13954051⟩,
  ⟨398,402,11,.geometry,4120087048,13251860⟩,
  ⟨402,407,11,.geometry,4053535241,12324672⟩,
  ⟨407,411,11,.geometry,3757560811,10825134⟩,
  ⟨411,418,11,.geometry,4024529417,10952585⟩,
  ⟨418,452,11,.geometry,3835387116,9880250⟩,
  ⟨452,458,11,.geometry,4248526230,10332870⟩,
  ⟨458,463,11,.geometry,3849419987,8839557⟩,
  ⟨463,470,11,.geometry,3947975594,8563435⟩,
  ⟨470,475,11,.geometry,4455070970,9111799⟩,
  ⟨475,482,11,.geometry,4028400083,7772175⟩,
  ⟨482,516,11,.geometry,4118260717,7487330⟩,
  ⟨516,522,11,.geometry,4036084948,6922607⟩,
  ⟨522,528,11,.geometry,4091520385,6615293⟩,
  ⟨528,533,11,.geometry,4529129702,6889342⟩,
  ⟨533,540,11,.geometry,4005812790,5735269⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 65356985539 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,11,.geometry,4127711794,5563584⟩,
  ⟨546,581,11,.geometry,4353851703,5517977⟩,
  ⟨581,589,11,.geometry,4391044537,5230770⟩,
  ⟨589,596,11,.geometry,4330592313,4844948⟩,
  ⟨596,604,11,.geometry,4536440569,4764542⟩,
  ⟨604,611,11,.geometry,4507016065,4446843⟩,
  ⟨611,647,11,.geometry,4373339515,4043070⟩,
  ⟨647,654,11,.geometry,4504796065,3905642⟩,
  ⟨654,662,10,.geometry,4458339310,3647782⟩,
  ⟨662,674,10,.geometry,4759518523,3672087⟩,
  ⟨674,716,10,.geometry,4606374006,3349689⟩,
  ⟨716,728,10,.geometry,4747134472,3252118⟩,
  ⟨728,735,10,.geometry,2406735568,1575797⟩,
  ⟨735,769,10,.off,2283078551,0⟩,
  ⟨769,782,10,.off,4657069675,0⟩,
  ⟨782,795,10,.off,4892351485,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 67989209000 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,10,.off,4777867950,0⟩,
  ⟨837,852,10,.off,4837023423,0⟩,
  ⟨852,866,10,.off,4887521765,0⟩,
  ⟨866,910,10,.off,4910975888,0⟩,
  ⟨910,924,10,.off,4940205370,0⟩,
  ⟨924,968,10,.off,5153651552,0⟩,
  ⟨968,981,10,.off,5109216963,0⟩,
  ⟨981,1024,10,.off,5241549951,0⟩,
  ⟨1024,1037,10,.off,5132044601,0⟩,
  ⟨1037,1051,10,.off,5459684771,0⟩,
  ⟨1051,1053,10,.off,547794296,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 153488 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 153488 50997536530 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149810073587 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68450589643) (y := 81359483944) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 236658114279 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86848040692) (y := 149810073587) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 124447924503 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 63375601716) (y := 61072322787) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 187223589920 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62775665417) (y := 124447924503) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 423881704199 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 236658114279) (y := 187223589920) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 123626473181 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 61563681273) (y := 62062791908) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 185411343227 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 61784870046) (y := 123626473181) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_153488 (atoms : Atoms) : Ideal.Paid params 45110 153488 118986745530 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 153488)
    (x := 67989209000) (y := 50997536530) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_153488 (atoms : Atoms) : Ideal.Paid params 20670 153488 184343731069 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 153488)
    (x := 65356985539) (y := 118986745530) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_153488 atoms)

private theorem M1996_153488 (atoms : Atoms) : Ideal.Paid params 1996 153488 369755074296 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 153488)
    (x := 185411343227) (y := 184343731069) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_153488 atoms)

private theorem M29_153488 (atoms : Atoms) : Ideal.Paid params 29 153488 793636778495 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 153488)
    (x := 423881704199) (y := 369755074296) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_153488 atoms)

private theorem budget : ticks 206202089684 ≤ params.sharpMainLo - ticks 793636778495 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 206202089684 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 793636778495) (amount := 206202089684)
    valid logRange (M29_153488 atoms) budget

end Ideal.G188
