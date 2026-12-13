import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G007 and Blocks.VerifiedGroups.V007. -/
namespace Ideal.G007

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨3626739360000,3808076328000,19,16843⟩
def heads : Array DesignQuote := #[
  ⟨1,4,214228159529943206014,71479745384626690314,5861286193667375941918681⟩,
  ⟨1,5,415037607583477546005,113223166245727579014,5444675165195920298988186⟩,
  ⟨1,6,711180456567868888217,169365722167904841681,5186089009592947830962362⟩,
  ⟨2,5,534189579296870080603,128044425787421827136,5344113882461431005867032⟩,
  ⟨2,6,973452660183724554601,201177492054468524558,5028962005320308310460559⟩,
  ⟨3,6,1300914996596872809224,236565594346266974585,5003372750338764159978837⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,5,.progression 4,27992392337,1682982103⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 1,22943498325,1186914953⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 1,18076093577,786919810⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 0,16886529113,699942548⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 90255272766 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 0,14111398204,512363851⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 0,12724184546,431248080⟩,
  ⟨22,24,5,.progression 9,12129748759,398137148⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 9,11096095392,339970824⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,5,.progression 9,9844083636,276569610⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,4,.progression 9,8848588869,231848218⟩,
  ⟨35,66,4,.progression 9,8562623245,220000973⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 79726861355 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,4,.progression 9,7802060729,190330069⟩,
  ⟨70,72,4,.progression 9,7366109153,174609635⟩,
  ⟨72,75,4,.progression 9,7168494328,167844683⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,4,.progression 9,6632583109,150422947⟩,
  ⟨79,80,4,.progression 8,6319900557,139151413⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,4,.progression 8,5901384995,124480929⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,4,.progression 8,5426951662,109182323⟩,
  ⟨84,85,4,.progression 8,10340204403,202999542⟩,
  ⟨85,86,4,.progression 8,9784564321,187254311⟩,
  ⟨86,87,4,.progression 8,4683192331,88013912⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 72959735352 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8249344318,148748273⟩,
  ⟨90,91,4,.progression 8,3894187994,69313702⟩,
  ⟨91,92,4,.progression 8,3840098971,68169194⟩,
  ⟨92,93,4,.progression 8,7146802658,125698879⟩,
  ⟨93,94,4,.progression 7,3422792798,59799772⟩,
  ⟨94,95,4,.progression 7,3304451535,56876454⟩,
  ⟨95,96,4,.progression 7,6354082025,107722383⟩,
  ⟨96,97,4,.progression 7,6022511249,100259566⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 7,11184965365,182635163⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2599684999,41907790⟩,
  ⟨129,130,4,.progression 7,7316307592,117299008⟩,
  ⟨130,131,4,.progression 7,6998153131,112104679⟩,
  ⟨131,132,4,.progression 7,2220247437,35641395⟩,
  ⟨132,133,4,.progression 7,4302692720,69287541⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 78151786591 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,6192212363,100317862⟩,
  ⟨134,135,4,.progression 7,4001446060,65212459⟩,
  ⟨135,136,4,.progression 7,1933725395,31765603⟩,
  ⟨136,137,4,.progression 7,7321387284,122237895⟩,
  ⟨137,138,4,.progression 7,1738361896,29567555⟩,
  ⟨138,139,4,.progression 7,5039924986,86942810⟩,
  ⟨139,140,2,.progression 7,4851456573,85191345⟩,
  ⟨140,141,3,.progression 7,4638687284,83387398⟩,
  ⟨141,142,3,.progression 7,4453725529,81976357⟩,
  ⟨142,143,3,.progression 7,4253533914,80567007⟩,
  ⟨143,144,3,.progression 7,5435382556,105899937⟩,
  ⟨144,145,3,.progression 7,6490851658,130591134⟩,
  ⟨145,146,1,.progression 7,3705796987,77362639⟩,
  ⟨146,147,1,.progression 7,3586602090,76809077⟩,
  ⟨147,148,1,.progression 7,3436152661,76175227⟩,
  ⟨148,149,1,.progression 7,3285264035,75618293⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 71674133869 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,1,.progression 7,5276150264,125388919⟩,
  ⟨150,151,1,.progression 7,6056822303,149713029⟩,
  ⟨151,152,1,.progression 7,4815709288,124247125⟩,
  ⟨152,153,1,.progression 7,4643173036,123947101⟩,
  ⟨153,154,1,.progression 7,3557880804,98957310⟩,
  ⟨154,155,1,.progression 7,5110486356,148258816⟩,
  ⟨155,156,1,.progression 7,3291121688,98800257⟩,
  ⟨156,157,1,.progression 7,5496163827,172938424⟩,
  ⟨157,158,1,.progression 7,3781705203,123620179⟩,
  ⟨158,159,0,.progression 7,4372952597,148511049⟩,
  ⟨159,160,0,.progression 7,4178301567,148787587⟩,
  ⟨160,161,0,.progression 7,4666452175,173978690⟩,
  ⟨161,162,0,.progression 7,5742451798,224291136⟩,
  ⟨162,163,0,.progression 6,4883143147,199571585⟩,
  ⟨163,192,0,.progression 6,3521249930,149689232⟩,
  ⟨192,193,0,.progression 6,4495124865,199724903⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 76299314190 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,0,.progression 6,4318971194,199958783⟩,
  ⟨194,195,0,.progression 6,4697781578,225255889⟩,
  ⟨195,196,0,.geometry,2987019104,141496692⟩,
  ⟨196,197,0,.geometry,6674559187,297678866⟩,
  ⟨197,198,0,.geometry,4118507754,173319743⟩,
  ⟨198,199,0,.geometry,5724708644,227948807⟩,
  ⟨199,200,0,.geometry,4217828555,157668338⟩,
  ⟨200,201,9,.geometry,4066235773,144197417⟩,
  ⟨201,202,9,.geometry,4279416178,143585377⟩,
  ⟨202,256,9,.geometry,4104719492,130646060⟩,
  ⟨256,257,9,.geometry,5365652675,161778983⟩,
  ⟨257,258,9,.geometry,3785119682,108529587⟩,
  ⟨258,260,9,.geometry,4930858082,133154180⟩,
  ⟨260,261,9,.geometry,5358039709,136815468⟩,
  ⟨261,262,9,.geometry,3933110128,95041384⟩,
  ⟨262,264,9,.geometry,4060311519,92601660⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 75192516488 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,9,.geometry,6414565388,138558659⟩,
  ⟨265,266,9,.geometry,4009553169,81577501⟩,
  ⟨266,267,9,.geometry,4622935627,88819300⟩,
  ⟨267,269,9,.geometry,3699478457,66999809⟩,
  ⟨269,270,9,.geometry,4994568524,85713053⟩,
  ⟨270,271,9,.geometry,5021467961,80984852⟩,
  ⟨271,273,9,.geometry,4844488546,73935562⟩,
  ⟨273,274,9,.geometry,5078939586,72831096⟩,
  ⟨274,275,9,.geometry,4687780914,63298433⟩,
  ⟨275,277,9,.geometry,4719320836,60099384⟩,
  ⟨277,278,9,.geometry,4735373401,56653135⟩,
  ⟨278,279,9,.geometry,4752273724,53498981⟩,
  ⟨279,281,9,.geometry,5283102514,55731487⟩,
  ⟨281,282,9,.geometry,4428654505,44015183⟩,
  ⟨282,283,9,.geometry,5261805503,49023122⟩,
  ⟨283,284,9,.geometry,4932405476,43198841⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 78601652529 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,9,.geometry,5086889870,41913050⟩,
  ⟨286,287,8,.geometry,5658340807,43611304⟩,
  ⟨287,288,8,.geometry,4860109411,35282748⟩,
  ⟨288,290,8,.geometry,5503666987,37744006⟩,
  ⟨290,291,8,.geometry,4372117449,28311725⟩,
  ⟨291,320,8,.geometry,5866236685,35809134⟩,
  ⟨320,322,8,.geometry,4906979731,28175177⟩,
  ⟨322,323,8,.geometry,4970993756,26942864⟩,
  ⟨323,325,8,.geometry,5930826642,30247232⟩,
  ⟨325,326,8,.geometry,5816127400,27800130⟩,
  ⟨326,327,8,.geometry,5507176144,24762696⟩,
  ⟨327,328,8,.geometry,5216758872,22064985⟩,
  ⟨328,330,8,.geometry,5338330696,21232699⟩,
  ⟨330,331,8,.geometry,5442554125,20302184⟩,
  ⟨331,332,8,.geometry,5351860027,18710851⟩,
  ⟨332,334,8,.geometry,6162960579,20224012⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 86455063978 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,5794144967,17824993⟩,
  ⟨335,336,8,.geometry,5695574792,16407234⟩,
  ⟨336,340,8,.geometry,5599195216,15084325⟩,
  ⟨340,341,8,.geometry,6456863812,16290840⟩,
  ⟨341,342,8,.geometry,1467998959,3548492⟩,
  ⟨342,345,8,.off,4796950802,0⟩,
  ⟨345,348,8,.off,4463469457,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 16843 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 16843 34343353889 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 169982134121 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 90255272766) (y := 79726861355) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 149825920460 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 78151786591) (y := 71674133869) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 222785655812 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 72959735352) (y := 149825920460) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 392767789933 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 169982134121) (y := 222785655812) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M569_2671 (atoms : Atoms) : Ideal.Paid params 569 2671 151491830678 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 2671)
    (x := 76299314190) (y := 75192516488) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M5821_16843 (atoms : Atoms) : Ideal.Paid params 5821 16843 120798417867 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 16843)
    (x := 86455063978) (y := 34343353889) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M2671_16843 (atoms : Atoms) : Ideal.Paid params 2671 16843 199400070396 [] :=
  Ideal.Paid.append (o := params) (a := 2671) (b := 5821) (c := 16843)
    (x := 78601652529) (y := 120798417867) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M5821_16843 atoms)

private theorem M569_16843 (atoms : Atoms) : Ideal.Paid params 569 16843 350891901074 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 2671) (c := 16843)
    (x := 151491830678) (y := 199400070396) (xs := []) (ys := [])
    (by decide) (by decide) (M569_2671 atoms) (M2671_16843 atoms)

private theorem M19_16843 (atoms : Atoms) : Ideal.Paid params 19 16843 743659691007 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 16843)
    (x := 392767789933) (y := 350891901074) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_16843 atoms)

private theorem budget : ticks 255929842158 ≤ params.sharpMainLo - ticks 743659691007 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 255929842158 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 743659691007) (amount := 255929842158)
    valid logRange (M19_16843 atoms) budget

end Ideal.G007
