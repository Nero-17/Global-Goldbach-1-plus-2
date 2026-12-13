import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G066 and Blocks.VerifiedGroups.V066. -/
namespace Ideal.G066

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨37023722705780,38245505555070,23,44921⟩
def heads : Array DesignQuote := #[
  ⟨1,4,70992050043271803857,23687799927083360653,6206062837119771658796774⟩,
  ⟨1,5,137537467468279922490,37521226393687160509,5764945625657827104617591⟩,
  ⟨2,5,177023113083675064967,42432869948121768099,5658469057373909453608823⟩,
  ⟨2,6,322588969996625131853,66668566822337470263,5324779097841274672322416⟩,
  ⟨2,7,520256789718978189377,97817091135903779152,5056686309840696301032482⟩,
  ⟨3,7,747674554898657205518,122020406393858704631,5010895047587642430286151⟩,
  ⟨4,7,1018766864508119597026,147174445905230033583,5001784329319301262231086⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,6,.progression 4,22881308898,1111317671⟩,
  ⟨4,5,7,.geometry,0,0⟩,
  ⟨5,6,7,.geometry,0,0⟩,
  ⟨6,7,7,.geometry,0,0⟩,
  ⟨7,8,7,.geometry,0,0⟩,
  ⟨8,9,7,.geometry,0,0⟩,
  ⟨9,10,5,.progression 3,18010441654,732116668⟩,
  ⟨10,11,7,.geometry,0,0⟩,
  ⟨11,12,5,.progression 3,16818255878,649840461⟩,
  ⟨12,13,7,.geometry,0,0⟩,
  ⟨13,14,7,.geometry,0,0⟩,
  ⟨14,15,7,.geometry,0,0⟩,
  ⟨15,16,7,.geometry,0,0⟩,
  ⟨16,17,7,.geometry,0,0⟩,
  ⟨17,18,5,.progression 2,14036757028,472731008⟩,
  ⟨18,19,7,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74712769266 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,7,.geometry,0,0⟩,
  ⟨20,22,5,.progression 1,12646189060,392796311⟩,
  ⟨22,24,5,.progression 1,12050274869,360855494⟩,
  ⟨24,25,7,.geometry,0,0⟩,
  ⟨25,27,5,.progression 1,11013978700,308982614⟩,
  ⟨27,28,7,.geometry,0,0⟩,
  ⟨28,29,7,.geometry,0,0⟩,
  ⟨29,31,5,.progression 0,9758620287,250912400⟩,
  ⟨31,32,7,.geometry,0,0⟩,
  ⟨32,33,7,.geometry,0,0⟩,
  ⟨33,35,5,.progression 0,8763139883,207608712⟩,
  ⟨35,66,5,.progression 0,8477918443,196118703⟩,
  ⟨66,67,7,.geometry,0,0⟩,
  ⟨67,70,5,.progression 0,7719316096,167310946⟩,
  ⟨70,72,5,.progression 0,7284460513,152020614⟩,
  ⟨72,75,5,.progression 10,7087321886,145144240⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86982969771 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,7,.geometry,0,0⟩,
  ⟨76,79,5,.progression 10,6552689263,126201980⟩,
  ⟨79,80,5,.progression 10,6240725829,115868418⟩,
  ⟨80,81,7,.geometry,0,0⟩,
  ⟨81,82,5,.progression 10,5823135774,102803948⟩,
  ⟨82,83,7,.geometry,0,0⟩,
  ⟨83,84,5,.progression 10,5349707393,89158703⟩,
  ⟨84,85,5,.progression 10,10186745728,164589028⟩,
  ⟨85,86,5,.progression 10,9632182155,150502700⟩,
  ⟨86,87,5,.progression 10,4607385789,70221590⟩,
  ⟨87,88,7,.geometry,0,0⟩,
  ⟨88,89,7,.geometry,0,0⟩,
  ⟨89,90,5,.progression 10,8099598407,115922931⟩,
  ⟨90,91,4,.progression 9,3818775390,53277237⟩,
  ⟨91,92,4,.progression 9,3764222161,52009439⟩,
  ⟨92,93,4,.progression 9,6990494352,92188266⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 72198406481 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,4,.progression 9,3343319418,42953216⟩,
  ⟨94,95,4,.progression 9,3223922631,40593629⟩,
  ⟨95,96,4,.progression 9,6190715810,76312759⟩,
  ⟨96,97,4,.progression 9,5856099165,70270479⟩,
  ⟨97,98,7,.geometry,0,0⟩,
  ⟨98,99,4,.progression 9,10843968153,126013960⟩,
  ⟨99,128,7,.geometry,0,0⟩,
  ⟨128,129,4,.progression 9,2512505486,28444513⟩,
  ⟨129,130,4,.progression 9,7049884313,78431444⟩,
  ⟨130,131,4,.progression 9,6728416707,74158159⟩,
  ⟨131,132,4,.progression 9,2129134852,23292788⟩,
  ⟨132,133,4,.progression 9,4118956301,44929821⟩,
  ⟨133,134,4,.progression 8,5913686277,63836561⟩,
  ⟨134,135,4,.progression 8,3814317163,40620014⟩,
  ⟨135,136,4,.progression 8,1839382889,19324774⟩,
  ⟨136,137,4,.progression 8,6939089266,71571404⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 71304151952 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,4,.progression 8,1641655193,16696438⟩,
  ⟨138,139,4,.progression 8,4747581589,47932708⟩,
  ⟨139,140,4,.progression 8,4559911224,45754698⟩,
  ⟨140,141,4,.progression 8,4352184060,43469535⟩,
  ⟨141,142,4,.progression 8,4176852293,41643072⟩,
  ⟨142,143,4,.progression 8,3987067275,39773523⟩,
  ⟨143,144,4,.progression 8,5092339626,50951492⟩,
  ⟨144,145,4,.progression 8,6077761800,61169290⟩,
  ⟨145,146,4,.progression 8,3468570721,35239266⟩,
  ⟨146,147,4,.progression 8,3357788535,34383386⟩,
  ⟨147,148,4,.progression 8,3217953879,33358152⟩,
  ⟨148,149,4,.progression 8,3077705554,32395018⟩,
  ⟨149,150,4,.progression 8,4944265752,52795768⟩,
  ⟨150,151,4,.progression 8,5677902380,61811493⟩,
  ⟨151,152,4,.progression 8,4516250798,50302577⟩,
  ⟨152,153,4,.progression 8,4355853871,49466272⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 67948787238 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,3,.progression 8,3330784904,38867477⟩,
  ⟨154,155,3,.progression 8,4773476447,57363607⟩,
  ⟨155,156,3,.progression 8,3068275545,37799033⟩,
  ⟨156,157,3,.progression 8,5110254915,65228904⟩,
  ⟨157,158,3,.progression 8,3508233954,46137083⟩,
  ⟨158,159,3,.progression 8,4056510151,54916808⟩,
  ⟨159,160,3,.progression 8,3879729641,54455252⟩,
  ⟨160,161,3,.progression 8,4337238705,63098172⟩,
  ⟨161,162,3,.progression 8,5342804445,80663549⟩,
  ⟨162,163,2,.progression 8,4541809420,71365891⟩,
  ⟨163,192,2,.progression 8,3269407807,53348187⟩,
  ⟨192,193,2,.progression 8,4165174638,70934279⟩,
  ⟨193,194,2,.progression 8,3994119104,70807771⟩,
  ⟨194,195,2,.progression 8,4336944108,79579888⟩,
  ⟨195,196,2,.progression 8,2750573306,53021589⟩,
  ⟨196,197,1,.progression 8,6128376341,123738088⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 67615039009 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 8,3768755217,79605429⟩,
  ⟨198,199,1,.progression 8,5221190255,115122632⟩,
  ⟨199,200,1,.progression 8,3831812914,88720290⟩,
  ⟨200,201,1,.progression 8,3684229027,88892609⟩,
  ⟨201,202,1,.progression 8,3880139552,98029095⟩,
  ⟨202,256,1,.progression 7,3724344959,98100053⟩,
  ⟨256,257,1,.progression 7,4872028683,133784522⟩,
  ⟨257,258,1,.progression 7,3439324839,98164443⟩,
  ⟨258,260,1,.progression 7,4484276599,134025382⟩,
  ⟨260,261,1,.progression 7,4876826888,152142273⟩,
  ⟨261,262,1,.geometry,3582890099,108645637⟩,
  ⟨262,264,0,.geometry,3693596253,105856657⟩,
  ⟨264,265,0,.geometry,5820528744,158391885⟩,
  ⟨265,266,0,.geometry,3627797629,93254431⟩,
  ⟨266,267,0,.geometry,4170892894,101532772⟩,
  ⟨267,269,0,.geometry,3327634872,76590034⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 67737127568 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4479778005,97981809⟩,
  ⟨270,271,0,.geometry,4488685156,92576769⟩,
  ⟨271,273,0,.geometry,4317095135,84518417⟩,
  ⟨273,274,0,.geometry,4509773890,83255802⟩,
  ⟨274,275,0,.geometry,4147616312,72358623⟩,
  ⟨275,277,0,.geometry,4160651227,68701625⟩,
  ⟨277,278,0,.geometry,4158543917,64762042⟩,
  ⟨278,279,0,.geometry,4157156049,61156365⟩,
  ⟨279,281,0,.geometry,4601855300,63708338⟩,
  ⟨281,282,10,.geometry,3840302328,50315020⟩,
  ⟨282,283,10,.geometry,4521657131,56039660⟩,
  ⟨283,284,10,.geometry,4201167713,49381695⟩,
  ⟨284,286,10,.geometry,4294139450,47911800⟩,
  ⟨286,287,10,.geometry,4731368476,49853021⟩,
  ⟨287,288,10,.geometry,4053117995,40332386⟩,
  ⟨288,290,10,.geometry,4577863149,43145804⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 70266770409 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,10,.geometry,3626827848,32363530⟩,
  ⟨291,320,10,.geometry,4852327983,40933815⟩,
  ⟨320,322,10,.geometry,4046481497,32207257⟩,
  ⟨322,323,10,.geometry,4087161069,30798495⟩,
  ⟨323,325,10,.geometry,4860750368,34575607⟩,
  ⟨325,326,10,.geometry,4750092290,31778191⟩,
  ⟨326,327,10,.geometry,4482589417,28305993⟩,
  ⟨327,328,10,.geometry,4231536304,25222147⟩,
  ⟨328,330,10,.geometry,4314793937,24270648⟩,
  ⟨330,331,10,.geometry,4382426297,23206859⟩,
  ⟨331,332,10,.geometry,4292634822,21387711⟩,
  ⟨332,334,10,.geometry,4924069378,23117191⟩,
  ⟨334,335,10,.geometry,4610823643,20374818⟩,
  ⟨335,336,10,.geometry,4513584115,18754090⟩,
  ⟨336,340,10,.geometry,4418167892,17241789⟩,
  ⟨340,341,10,.geometry,5073249461,18620677⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 71890675139 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,10,.geometry,4901382681,16891436⟩,
  ⟨345,349,10,.geometry,4446426287,14363811⟩,
  ⟨349,352,10,.geometry,4862362015,14750600⟩,
  ⟨352,384,10,.geometry,4978932114,14174358⟩,
  ⟨384,389,9,.geometry,4571094137,12242499⟩,
  ⟨389,394,9,.geometry,5053490964,12798645⟩,
  ⟨394,398,9,.geometry,5143880349,12259777⟩,
  ⟨398,402,9,.geometry,5182567818,11642872⟩,
  ⟨402,407,9,.geometry,5121073513,10828287⟩,
  ⟨407,411,9,.geometry,4767568792,9510840⟩,
  ⟨411,418,9,.geometry,5130162724,9622847⟩,
  ⟨418,452,9,.geometry,4911704526,8680731⟩,
  ⟨452,458,9,.geometry,5467895812,9078436⟩,
  ⟨458,463,9,.geometry,4979548061,7766446⟩,
  ⟨463,470,9,.geometry,5133569630,7523880⟩,
  ⟨470,475,9,.geometry,5824710100,8005717⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 80656510705 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,476,9,.geometry,34073002,45299⟩,
  ⟨476,482,9,.off,5262032020,0⟩,
  ⟨482,516,9,.off,5445664177,0⟩,
  ⟨516,522,9,.off,5367908039,0⟩,
  ⟨522,528,9,.off,5474168685,0⟩,
  ⟨528,533,9,.off,6097761393,0⟩,
  ⟨533,538,9,.off,5032517304,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 44921 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 44921 32714169919 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 161695739037 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74712769266) (y := 86982969771) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 139252939190 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 71304151952) (y := 67948787238) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 211451345671 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 72198406481) (y := 139252939190) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 373147084708 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 161695739037) (y := 211451345671) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 138003897977 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 67737127568) (y := 70266770409) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 205618936986 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 67615039009) (y := 138003897977) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_44921 (atoms : Atoms) : Ideal.Paid params 15427 44921 113370680624 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 44921)
    (x := 80656510705) (y := 32714169919) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_44921 (atoms : Atoms) : Ideal.Paid params 7073 44921 185261355763 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 44921)
    (x := 71890675139) (y := 113370680624) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_44921 atoms)

private theorem M689_44921 (atoms : Atoms) : Ideal.Paid params 689 44921 390880292749 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 44921)
    (x := 205618936986) (y := 185261355763) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_44921 atoms)

private theorem M23_44921 (atoms : Atoms) : Ideal.Paid params 23 44921 764027377457 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 44921)
    (x := 373147084708) (y := 390880292749) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_44921 atoms)

private theorem budget : ticks 235694130939 ≤ params.sharpMainLo - ticks 764027377457 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 235694130939 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 764027377457) (amount := 235694130939)
    valid logRange (M23_44921 atoms) budget

end Ideal.G066
