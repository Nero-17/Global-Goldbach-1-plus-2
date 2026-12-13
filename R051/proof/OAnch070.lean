import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G070 and Blocks.VerifiedGroups.V070. -/
namespace Ideal.G070

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨42049152000000,43436774016000,23,51844⟩
def heads : Array DesignQuote := #[
  ⟨1,4,66614829590091438379,22227272946944543802,6206062699558605217065734⟩,
  ⟨1,5,129057200166650192877,35207766990763864002,5764945497874292591342925⟩,
  ⟨1,6,221143731576776104447,52665802238462432854,5491148614070236478825319⟩,
  ⟨2,5,166108256138187815538,39816571617558139488,5658468931950492992030522⟩,
  ⟨2,6,302698843890535866425,62557959637586538388,5324778979814299604899690⟩,
  ⟨2,7,488178895536292595917,91785948473332513308,5056686197756161328059534⟩,
  ⟨3,7,701574624744738601847,114496951441760211552,5010894936518098702760004⟩,
  ⟨4,7,955952039370830003434,138100059525184481053,5001784218451702159664077⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22872310973,1104413695⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,6,.progression 4,18003388372,727408749⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,6,.progression 4,16811148088,645075334⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,6,.progression 3,14029505532,469776307⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74663027050 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12638854522,390251374⟩,
  ⟨22,24,6,.progression 1,12042902059,358287774⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 1,11006534624,306372406⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 0,9751080357,249326028⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8755514765,205990140⟩,
  ⟨35,66,6,.progression 0,8470266169,194490012⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7711589767,165654173⟩,
  ⟨70,72,6,.progression 0,7276689093,150346602⟩,
  ⟨72,75,6,.progression 0,7079528048,143747084⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86897424997 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 11,6544833405,125273103⟩,
  ⟨79,80,6,.progression 11,6232831205,114930829⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 11,5815185713,101853984⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5341690247,88193624⟩,
  ⟨84,85,6,.progression 11,10170633211,162641232⟩,
  ⟨85,86,6,.progression 11,9615981435,148534938⟩,
  ⟨86,87,6,.progression 11,4599250266,69229775⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,8083121552,113892859⟩,
  ⟨90,91,6,.progression 11,3811376337,52369083⟩,
  ⟨91,92,6,.progression 11,3757345035,51331212⟩,
  ⟨92,93,5,.progression 10,6978074837,91039304⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 72069613186 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 10,3337081437,42373953⟩,
  ⟨94,95,5,.progression 10,3217661380,40010431⟩,
  ⟨95,96,5,.progression 10,6178141148,75137537⟩,
  ⟨96,97,5,.progression 10,5843454197,69083295⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,5,.progression 10,10818480126,123606052⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,5,.progression 10,2506084608,27834256⟩,
  ⟨129,130,5,.progression 10,7030493331,76578781⟩,
  ⟨130,131,5,.progression 10,6708935718,72290186⟩,
  ⟨131,132,5,.progression 10,2122607684,22664425⟩,
  ⟨132,133,5,.progression 10,4105858581,43665739⟩,
  ⟨133,134,5,.progression 10,5893954375,62473913⟩,
  ⟨134,135,5,.progression 9,3801119475,39821492⟩,
  ⟨135,136,5,.progression 9,1832760452,18922840⟩,
  ⟨136,137,5,.progression 9,6912446635,69946271⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 71093488318 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 9,1634958450,16286049⟩,
  ⟨138,139,5,.progression 9,4727418759,46693307⟩,
  ⟨139,140,5,.progression 9,4539668381,44506210⟩,
  ⟨140,141,5,.progression 9,4331848573,42210511⟩,
  ⟨141,142,5,.progression 9,4156434643,40374710⟩,
  ⟨142,143,5,.progression 9,3966556477,38494564⟩,
  ⟨143,144,5,.progression 9,5064876429,49233079⟩,
  ⟨144,145,5,.progression 9,6043277000,59003540⟩,
  ⟨145,146,5,.progression 9,3447778262,33928246⟩,
  ⟨146,147,5,.progression 9,3336929382,33064789⟩,
  ⟨147,148,5,.progression 9,3197007367,32029608⟩,
  ⟨148,149,5,.progression 9,3056666940,31055985⟩,
  ⟨149,150,5,.progression 9,4909073877,50549535⟩,
  ⟨150,151,5,.progression 9,5635488372,59095075⟩,
  ⟨151,152,5,.progression 9,4480742398,48020271⟩,
  ⟨152,153,5,.progression 9,4320217542,47169399⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 67520657730 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3310410354,37016119⟩,
  ⟨154,155,4,.progression 9,4745263847,54565503⟩,
  ⟨155,156,4,.progression 9,3049399566,35922335⟩,
  ⟨156,157,4,.progression 9,5077060914,61917728⟩,
  ⟨157,158,4,.progression 9,3484431055,43756419⟩,
  ⟨158,159,4,.progression 9,4027841813,52042474⟩,
  ⟨159,160,4,.progression 9,3850934715,51559730⟩,
  ⟨160,161,4,.progression 9,4303502104,59696207⟩,
  ⟨161,162,4,.progression 9,5299243832,76258627⟩,
  ⟨162,163,4,.progression 9,4509336300,67422376⟩,
  ⟨163,192,2,.progression 9,3250814786,50371790⟩,
  ⟨192,193,3,.progression 9,4141618020,66937852⟩,
  ⟨193,194,3,.progression 9,3970464302,66785515⟩,
  ⟨194,195,3,.progression 9,4310238727,75030201⟩,
  ⟨195,196,3,.progression 9,2732681191,49965160⟩,
  ⟨196,197,3,.progression 9,6089191450,116556270⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 67118237282 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 9,3745865842,74957738⟩,
  ⟨198,199,1,.progression 9,5187986259,108367162⟩,
  ⟨199,200,1,.progression 9,3806148056,83487054⟩,
  ⟨200,201,1,.progression 9,3658460424,83628491⟩,
  ⟨201,202,1,.progression 9,3851666987,92200720⟩,
  ⟨202,256,1,.progression 9,3695751789,92431675⟩,
  ⟨256,257,1,.progression 8,4832870211,126022081⟩,
  ⟨257,258,1,.progression 8,3410494990,92438151⟩,
  ⟨258,260,1,.progression 8,4444779246,126162016⟩,
  ⟨260,261,1,.progression 8,4831869853,143172864⟩,
  ⟨261,262,1,.geometry,3548366334,109087789⟩,
  ⟨262,264,1,.geometry,3664779617,106287458⟩,
  ⟨264,265,0,.geometry,5783887578,159036486⟩,
  ⟨265,266,0,.geometry,3603788894,93633945⟩,
  ⟨266,267,0,.geometry,4141954256,101945975⟩,
  ⟨267,269,0,.geometry,3303410027,76901728⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 67181841696 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4445724627,98380560⟩,
  ⟨270,271,0,.geometry,4452843972,92953523⟩,
  ⟨271,273,0,.geometry,4281107356,84862375⟩,
  ⟨273,274,0,.geometry,4470335286,83594621⟩,
  ⟨274,275,0,.geometry,4109656533,72653094⟩,
  ⟨275,277,0,.geometry,4120875267,68981212⟩,
  ⟨277,278,0,.geometry,4116927974,65025596⟩,
  ⟨278,279,0,.geometry,4113691933,61405245⟩,
  ⟨279,281,0,.geometry,4551480178,63967602⟩,
  ⟨281,282,0,.geometry,3798369599,50519778⟩,
  ⟨282,283,0,.geometry,4490696103,56267715⟩,
  ⟨283,284,11,.geometry,4172478453,49582654⟩,
  ⟨284,286,11,.geometry,4263467125,48106776⟩,
  ⟨286,287,11,.geometry,4695882520,50055896⟩,
  ⟨287,288,11,.geometry,4021219593,40496516⟩,
  ⟨288,290,11,.geometry,4540171393,43321382⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 69675102457 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,11,.geometry,3595596543,32495229⟩,
  ⟨291,320,11,.geometry,4808600388,41100388⟩,
  ⟨320,322,11,.geometry,4008284834,32338318⟩,
  ⟨322,323,11,.geometry,4046885023,30923822⟩,
  ⟨323,325,11,.geometry,4810665069,34716302⟩,
  ⟨325,326,11,.geometry,4698807234,31907502⟩,
  ⟨326,327,11,.geometry,4432055066,28421173⟩,
  ⟨327,328,11,.geometry,4181762589,25324777⟩,
  ⟨328,330,11,.geometry,4261869518,24369405⟩,
  ⟨330,331,11,.geometry,4326318376,23301285⟩,
  ⟨331,332,11,.geometry,4235294702,21474734⟩,
  ⟨332,334,11,.geometry,4855568826,23211248⟩,
  ⟨334,335,11,.geometry,4544028556,20457716⟩,
  ⟨335,336,11,.geometry,4445505384,18830391⟩,
  ⟨336,340,11,.geometry,4348794211,17311935⟩,
  ⟨340,341,11,.geometry,4990466837,18696430⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 71015383811 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4818255192,16960152⟩,
  ⟨345,349,11,.geometry,4368038032,14422242⟩,
  ⟨349,352,11,.geometry,4773434850,14810601⟩,
  ⟨352,384,11,.geometry,4884514213,14232013⟩,
  ⟨384,389,11,.geometry,4513948725,12292293⟩,
  ⟨389,394,10,.geometry,4995872814,12850698⟩,
  ⟨394,398,10,.geometry,5082560341,12309635⟩,
  ⟨398,402,10,.geometry,5118100288,11690218⟩,
  ⟨402,407,10,.geometry,5054584574,10872317⟩,
  ⟨407,411,10,.geometry,4703121477,9549509⟩,
  ⟨411,418,10,.geometry,5057849614,9661968⟩,
  ⟨418,452,10,.geometry,4839672338,8716018⟩,
  ⟨452,458,10,.geometry,5384373368,9115335⟩,
  ⟨458,463,10,.geometry,4900390830,7798009⟩,
  ⟨463,470,10,.geometry,5048737816,7554452⟩,
  ⟨470,475,10,.geometry,5724616836,8038242⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 79448945010 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,481,10,.geometry,4650049138,6148494⟩,
  ⟨481,482,10,.off,551145529,0⟩,
  ⟨482,516,10,.off,5344717111,0⟩,
  ⟨516,522,10,.off,5264732942,0⟩,
  ⟨522,528,10,.off,5365112817,0⟩,
  ⟨528,533,10,.off,5971815845,0⟩,
  ⟨533,540,10,.off,5311320302,0⟩,
  ⟨540,546,10,.off,5503914601,0⟩,
  ⟨546,581,10,.off,5839440038,0⟩,
  ⟨581,587,10,.off,5066523994,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 51844 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 51844 48874920811 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 161560452047 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74663027050) (y := 86897424997) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 138614146048 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 71093488318) (y := 67520657730) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 210683759234 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 72069613186) (y := 138614146048) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 372244211281 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 161560452047) (y := 210683759234) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 136856944153 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 67181841696) (y := 69675102457) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 203975181435 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 67118237282) (y := 136856944153) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_51844 (atoms : Atoms) : Ideal.Paid params 15427 51844 128323865821 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 51844)
    (x := 79448945010) (y := 48874920811) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_51844 (atoms : Atoms) : Ideal.Paid params 7073 51844 199339249632 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 51844)
    (x := 71015383811) (y := 128323865821) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_51844 atoms)

private theorem M689_51844 (atoms : Atoms) : Ideal.Paid params 689 51844 403314431067 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 51844)
    (x := 203975181435) (y := 199339249632) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_51844 atoms)

private theorem M23_51844 (atoms : Atoms) : Ideal.Paid params 23 51844 775558642348 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 51844)
    (x := 372244211281) (y := 403314431067) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_51844 atoms)

private theorem budget : ticks 224179906093 ≤ params.sharpMainLo - ticks 775558642348 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 224179906093 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 775558642348) (amount := 224179906093)
    valid logRange (M23_51844 atoms) budget

end Ideal.G070
