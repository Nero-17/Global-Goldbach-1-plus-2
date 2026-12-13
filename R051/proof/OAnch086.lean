import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G086 and Blocks.VerifiedGroups.V086. -/
namespace Ideal.G086

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨70507977520890,72834740779079,23,59833⟩
def heads : Array DesignQuote := #[
  ⟨1,4,51443383235682527705,17165073555690330740,6206062222770358576566192⟩,
  ⟨1,5,99664589629078859788,27189296301467492392,5764945054975406618918105⟩,
  ⟨1,6,170778533738051229299,40671312735956551378,5491148192206126093481361⟩,
  ⟨2,5,128277345683559424853,30748458534799608214,5658468497231797525692705⟩,
  ⟨2,6,233759634799500043867,48310558890252461367,5324778570731736885316673⟩,
  ⟨2,7,376996867846816497250,70881954825687778166,5056685809270149704159862⟩,
  ⟨3,7,541792155232245251631,88420590240256321483,5010894551550055912579295⟩,
  ⟨4,7,738235657252748787825,106648156319188201566,5001783834183601265465515⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22841124123,1080484474⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17971966292,707327917⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 4,16781838426,628559375⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,6,.progression 4,14004371810,457538637⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74473211054 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 3,12613432978,380410025⟩,
  ⟨22,24,6,.progression 3,12017347864,348999270⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,10980733418,297325409⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9724946924,240527714⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8729086067,200380161⟩,
  ⟨35,66,6,.progression 0,8443743349,188844956⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7684810275,159911788⟩,
  ⟨70,72,6,.progression 0,7249753311,144544466⟩,
  ⟨72,75,6,.progression 0,7052514569,137915850⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86595228394 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6517604961,120813892⟩,
  ⟨79,80,6,.progression 0,6205468398,111490064⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5787630761,98561403⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5313902779,84848654⟩,
  ⟨84,85,6,.progression 11,10114787145,155890157⟩,
  ⟨85,86,6,.progression 11,9559829656,141714665⟩,
  ⟨86,87,6,.progression 11,4571052503,65792135⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,8026012687,106856616⟩,
  ⟨90,91,6,.progression 11,3782661652,48814568⟩,
  ⟨91,92,6,.progression 11,3728588915,47767616⟩,
  ⟨92,93,6,.progression 11,6923967870,85772800⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71599829897 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3311392156,40298006⟩,
  ⟨94,95,6,.progression 10,3193043747,37989065⟩,
  ⟨95,96,6,.progression 10,6131212914,71064207⟩,
  ⟨96,97,6,.progression 10,5799527231,64968504⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10730138494,115260226⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2483829812,25719101⟩,
  ⟨129,130,5,.progression 10,6963284087,70157438⟩,
  ⟨130,131,5,.progression 10,6641414512,65815777⟩,
  ⟨131,132,5,.progression 10,2099984487,20486514⟩,
  ⟨132,133,5,.progression 10,4060461815,39284419⟩,
  ⟨133,134,5,.progression 10,5825563498,55851621⟩,
  ⟨134,135,5,.progression 10,3755376219,35807788⟩,
  ⟨135,136,5,.progression 10,1809807049,17179577⟩,
  ⟨136,137,5,.progression 9,6820103136,64313549⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 70349334949 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1611747503,14863641⟩,
  ⟨138,139,5,.progression 9,4657534284,42397533⟩,
  ⟨139,140,5,.progression 9,4469506581,40178940⟩,
  ⟨140,141,5,.progression 9,4261365664,37846722⟩,
  ⟨141,142,5,.progression 9,4085666957,35978558⟩,
  ⟨142,143,5,.progression 9,3895465940,34061679⟩,
  ⟨143,144,5,.progression 9,4969688839,43277047⟩,
  ⟨144,145,5,.progression 9,5923752497,51497033⟩,
  ⟨145,146,5,.progression 9,3375711486,29384239⟩,
  ⟨146,147,5,.progression 9,3264631446,28494520⟩,
  ⟨147,148,5,.progression 9,3124406643,27424866⟩,
  ⟨148,149,5,.progression 9,2983746991,26414886⟩,
  ⟨149,150,5,.progression 9,4787098649,42764074⟩,
  ⟨150,151,5,.progression 9,5488481185,49679950⟩,
  ⟨151,152,5,.progression 9,4357670089,40109782⟩,
  ⟨152,153,5,.progression 9,4196701829,39208417⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 66036758470 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3211176368,30599300⟩,
  ⟨154,155,5,.progression 9,4605508206,44867253⟩,
  ⟨155,156,5,.progression 9,2962162994,29417686⟩,
  ⟨156,157,5,.progression 9,4937906166,50441167⟩,
  ⟨157,158,5,.progression 9,3392445628,35505020⟩,
  ⟨158,159,5,.progression 9,3925479215,42080012⟩,
  ⟨159,160,4,.progression 9,3751131334,41523825⟩,
  ⟨160,161,4,.progression 9,4186570847,47904972⟩,
  ⟨161,162,4,.progression 9,5148262492,60991136⟩,
  ⟨162,163,4,.progression 9,4374550409,53754123⟩,
  ⟨163,192,4,.progression 9,3152268190,40055576⟩,
  ⟨192,193,4,.progression 9,4020770761,53086207⟩,
  ⟨193,194,4,.progression 9,3860117187,52844343⟩,
  ⟨194,195,4,.progression 9,4195717732,59260951⟩,
  ⟨195,196,4,.progression 9,2665004637,39371551⟩,
  ⟨196,197,2,.progression 9,5943254734,91664034⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 65105694056 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,3,.progression 9,3653003904,58848802⟩,
  ⟨198,199,3,.progression 9,5057732629,84952650⟩,
  ⟨199,200,3,.progression 9,3709159611,65348618⟩,
  ⟨200,201,3,.progression 9,3564028913,65383020⟩,
  ⟨201,202,3,.progression 9,3750771654,71999525⟩,
  ⟨202,256,1,.progression 9,3596647685,72106016⟩,
  ⟨256,257,1,.progression 9,4697146706,98514281⟩,
  ⟨257,258,1,.progression 9,3310570557,72394980⟩,
  ⟨258,260,1,.progression 8,4307881175,98907525⟩,
  ⟨260,261,1,.progression 8,4676048495,112084821⟩,
  ⟨261,262,1,.progression 8,3428706751,85751721⟩,
  ⟨262,264,1,.progression 8,3535352093,92441570⟩,
  ⟨264,265,1,.progression 8,5578708356,152079011⟩,
  ⟨265,266,1,.geometry,3482442826,95175157⟩,
  ⟨266,267,1,.geometry,4009891416,103624002⟩,
  ⟨267,269,1,.geometry,3204382456,78167526⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 64970254452 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.geometry,4320433396,99999896⟩,
  ⟨270,271,0,.geometry,4328618198,94483528⟩,
  ⟨271,273,0,.geometry,4156373479,86259199⟩,
  ⟨273,274,0,.geometry,4333640827,84970576⟩,
  ⟨274,275,0,.geometry,3978087693,73848951⟩,
  ⟨275,277,0,.geometry,3983011530,70116628⟩,
  ⟨277,278,0,.geometry,3972686844,66095901⟩,
  ⟨278,279,0,.geometry,3963045025,62415957⟩,
  ⟨279,281,0,.geometry,4376879672,65020488⟩,
  ⟨281,282,0,.geometry,3646436699,51351315⟩,
  ⟨282,283,0,.geometry,4302891644,57193857⟩,
  ⟨283,284,0,.geometry,4006621857,50398760⟩,
  ⟨284,286,0,.geometry,4104348935,48898587⟩,
  ⟨286,287,0,.geometry,4533603205,50879784⟩,
  ⟨287,288,0,.geometry,3893757971,41163060⟩,
  ⟨288,290,0,.geometry,4409015183,44034417⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 67356583062 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,11,.geometry,3487348625,33030072⟩,
  ⟨291,320,11,.geometry,4657040248,41776860⟩,
  ⟨320,322,11,.geometry,3875894940,32870570⟩,
  ⟨322,323,11,.geometry,3907287972,31432790⟩,
  ⟨323,325,11,.geometry,4637069080,35287685⟩,
  ⟨325,326,11,.geometry,4521052878,32432650⟩,
  ⟨326,327,11,.geometry,4256902656,28888937⟩,
  ⟨327,328,11,.geometry,4009246550,25741575⟩,
  ⟨328,330,11,.geometry,4078433119,24770474⟩,
  ⟨330,331,11,.geometry,4131847932,23684770⟩,
  ⟨331,332,11,.geometry,4036553451,21828152⟩,
  ⟨332,334,11,.geometry,4618145437,23593239⟩,
  ⟨334,335,11,.geometry,4312516323,20794385⟩,
  ⟨335,336,11,.geometry,4209544031,19140274⟩,
  ⟨336,340,11,.geometry,4108344550,17596822⟩,
  ⟨340,341,11,.geometry,4703541688,19004094⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 67982642829 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4530134737,17239236⟩,
  ⟨345,349,11,.geometry,4096343797,14659556⟩,
  ⟨349,352,11,.geometry,4465212675,15054298⟩,
  ⟨352,384,11,.geometry,4557261108,14466181⟩,
  ⟨384,389,11,.geometry,4199580734,12494537⟩,
  ⟨389,394,11,.geometry,4660723513,13062120⟩,
  ⟨394,398,11,.geometry,4764444022,12512146⟩,
  ⟨398,402,11,.geometry,4820727301,11882527⟩,
  ⟨402,407,11,.geometry,4784715276,11051161⟩,
  ⟨407,411,11,.geometry,4473785856,9706583⟩,
  ⟨411,418,10,.geometry,4807211852,9820881⟩,
  ⟨418,452,10,.geometry,4590008253,8859362⟩,
  ⟨452,458,10,.geometry,5094883969,9265232⟩,
  ⟨458,463,10,.geometry,4626031290,7926230⟩,
  ⟨463,470,10,.geometry,4754710131,7678655⟩,
  ⟨470,475,10,.geometry,5377692854,8170383⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 74787316456 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4873990754,6969185⟩,
  ⟨482,516,10,.geometry,4994833841,6713790⟩,
  ⟨516,522,10,.geometry,4907127300,6207431⟩,
  ⟨522,528,10,.geometry,4987124381,5931888⟩,
  ⟨528,530,10,.geometry,2241987900,2547175⟩,
  ⟨530,533,10,.off,3292116670,0⟩,
  ⟨533,540,10,.off,4908977966,0⟩,
  ⟨540,546,10,.off,5072284995,0⟩,
  ⟨546,581,10,.off,5365465941,0⟩,
  ⟨581,589,10,.off,5427127734,0⟩,
  ⟨589,596,10,.off,5368516756,0⟩,
  ⟨596,604,10,.off,5640978847,0⟩,
  ⟨604,609,10,.off,4569586131,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 59833 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 59833 61678488685 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 161068439448 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74473211054) (y := 86595228394) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 136386093419 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 70349334949) (y := 66036758470) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 207985923316 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 71599829897) (y := 136386093419) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 369054362764 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 161068439448) (y := 207985923316) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 132326837514 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 64970254452) (y := 67356583062) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 197432531570 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 65105694056) (y := 132326837514) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_59833 (atoms : Atoms) : Ideal.Paid params 15427 59833 136465805141 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 59833)
    (x := 74787316456) (y := 61678488685) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_59833 (atoms : Atoms) : Ideal.Paid params 7073 59833 204448447970 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 59833)
    (x := 67982642829) (y := 136465805141) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_59833 atoms)

private theorem M689_59833 (atoms : Atoms) : Ideal.Paid params 689 59833 401880979540 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 59833)
    (x := 197432531570) (y := 204448447970) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_59833 atoms)

private theorem M23_59833 (atoms : Atoms) : Ideal.Paid params 23 59833 770935342304 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 59833)
    (x := 369054362764) (y := 401880979540) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_59833 atoms)

private theorem budget : ticks 228862340096 ≤ params.sharpMainLo - ticks 770935342304 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 228862340096 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 770935342304) (amount := 228862340096)
    valid logRange (M23_59833 atoms) budget

end Ideal.G086
