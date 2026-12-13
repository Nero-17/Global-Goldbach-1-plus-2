import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G028 and Blocks.VerifiedGroups.V028. -/
namespace Ideal.G028

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨9531332163313,10007898771478,19,27042⟩
def heads : Array DesignQuote := #[
  ⟨1,4,132145784036703468635,44092471900224005569,5861283614172147376087341⟩,
  ⟨1,5,256014422608246775134,69842012576864008821,5444672769047166312590937⟩,
  ⟨1,6,438689067842689075099,104473698183536013195,5186086727245453928351790⟩,
  ⟨2,5,329513289824201063089,78984546120480009976,5344111530568722607609047⟩,
  ⟨2,6,600471532694304304292,124096873423908015674,5028959792122885639317586⟩,
  ⟨3,6,802466610165797970601,145926118862700018431,5003370548402924517960587⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,5,.progression 4,27917329705,1601552392⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 4,22866515339,1129965072⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 1,17996809917,742323465⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 1,16806588971,658217988⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 89719302849 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 1,14029727222,484098876⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 0,12641513354,402951361⟩,
  ⟨22,24,5,.progression 0,12046616587,370535324⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 0,11012104808,317904767⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,5,.progression 9,9758938471,260476073⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,5,.progression 9,8765225741,215398122⟩,
  ⟨35,66,5,.progression 9,8480519565,203438811⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 78989449082 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,5,.progression 9,7723293520,173456947⟩,
  ⟨70,72,5,.progression 9,7289235337,157545614⟩,
  ⟨72,75,5,.progression 9,7092464529,150687698⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,5,.progression 9,6558833344,133004863⟩,
  ⟨79,80,5,.progression 9,6247462508,123374941⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,4,.progression 9,5829865411,111220317⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,4,.progression 9,5354744872,98557928⟩,
  ⟨84,85,4,.progression 8,10194989486,182973135⟩,
  ⟨85,86,4,.progression 8,9638445848,167003283⟩,
  ⟨86,87,4,.progression 8,4609772884,77799123⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 71914731588 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8100397068,127796197⟩,
  ⟨90,91,4,.progression 8,3819240719,58719528⟩,
  ⟨91,92,4,.progression 8,3765029228,57545542⟩,
  ⟨92,93,4,.progression 8,6995472466,104153851⟩,
  ⟨93,94,4,.progression 8,3346767020,49181620⟩,
  ⟨94,95,4,.progression 8,3228128377,47011634⟩,
  ⟨95,96,4,.progression 8,6200769122,89550862⟩,
  ⟨96,97,4,.progression 8,5868299859,84022162⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 7,10874011024,154616005⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2521321849,34799494⟩,
  ⟨129,130,4,.progression 7,7079577874,95700444⟩,
  ⟨130,131,4,.progression 7,6760273144,90314718⟩,
  ⟨131,132,4,.progression 7,2140525919,28306753⟩,
  ⟨132,133,4,.progression 7,4142695227,54526293⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 75918753999 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,5951125710,77994527⟩,
  ⟨134,135,4,.progression 7,3840170982,50238813⟩,
  ⟨135,136,4,.progression 7,1852786333,24228659⟩,
  ⟨136,137,4,.progression 7,6995677210,91763885⟩,
  ⟨137,138,4,.progression 7,1656473207,21872075⟩,
  ⟨138,139,4,.progression 7,4793331075,63701924⟩,
  ⟨139,140,4,.progression 7,4607045509,61780058⟩,
  ⟨140,141,4,.progression 7,4400869288,59778541⟩,
  ⟨141,142,4,.progression 7,4226864226,58192410⟩,
  ⟨142,143,4,.progression 7,4038534006,56584334⟩,
  ⟨143,144,4,.progression 7,5162702204,73676770⟩,
  ⟨144,145,4,.progression 7,6167985091,89979630⟩,
  ⟨145,146,4,.progression 7,3524132833,52778778⟩,
  ⟨146,147,4,.progression 7,3414254632,52083132⟩,
  ⟨147,148,4,.progression 7,3275575147,51262774⟩,
  ⟨148,149,2,.progression 7,3135860907,50509145⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 67979813815 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,2,.progression 7,5036538787,83268229⟩,
  ⟨150,151,3,.progression 7,5774750833,98775578⟩,
  ⟨151,152,3,.progression 7,4584057243,81450014⟩,
  ⟨152,153,3,.progression 7,4414025838,80876820⟩,
  ⟨153,154,3,.progression 7,3376808433,64241214⟩,
  ⟨154,155,3,.progression 7,4842073161,95789617⟩,
  ⟨155,156,1,.progression 7,3112268721,63608986⟩,
  ⟨156,157,1,.progression 7,5181471683,110848260⟩,
  ⟨157,158,1,.progression 7,3555944739,78978695⟩,
  ⟨158,159,1,.progression 7,4110352435,94612421⟩,
  ⟨159,160,1,.progression 7,3929643005,94491628⟩,
  ⟨160,161,1,.progression 7,4391270856,110186091⟩,
  ⟨161,162,1,.progression 7,5407088813,141691398⟩,
  ⟨162,163,1,.progression 7,4600909735,126048330⟩,
  ⟨163,192,1,.progression 7,3319698499,94648809⟩,
  ⟨192,193,1,.progression 7,4240736046,126427586⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 71423582503 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,1,.progression 7,4077232386,126692245⟩,
  ⟨194,195,1,.progression 7,4437396799,142820866⟩,
  ⟨195,196,0,.progression 6,2819029096,95356472⟩,
  ⟨196,197,0,.progression 6,6280588186,222515829⟩,
  ⟨197,198,0,.progression 6,3864015466,143144572⟩,
  ⟨198,199,0,.progression 6,5355432825,207004397⟩,
  ⟨199,200,0,.progression 6,3932310341,159528349⟩,
  ⟨200,201,0,.geometry,3782526751,149007053⟩,
  ⟨201,202,0,.geometry,3985710783,148374582⟩,
  ⟨202,256,0,.geometry,3827622601,135003666⟩,
  ⟨256,257,0,.geometry,5009840066,167174983⟩,
  ⟨257,258,0,.geometry,3538447652,112149485⟩,
  ⟨258,260,0,.geometry,4616479007,137595382⟩,
  ⟨260,261,0,.geometry,5023721476,141378763⟩,
  ⟨261,262,0,.geometry,3693146165,98211342⟩,
  ⟨262,264,0,.geometry,3818663342,95690224⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 70343811152 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,0,.geometry,6042087410,143180004⟩,
  ⟨265,266,9,.geometry,3765789736,84298331⟩,
  ⟨266,267,9,.geometry,4329000373,91781637⟩,
  ⟨267,269,9,.geometry,3453321930,69234392⟩,
  ⟨269,270,9,.geometry,4648414649,88571732⟩,
  ⟨270,271,9,.geometry,4656989967,83685803⟩,
  ⟨271,273,9,.geometry,4478387217,76401379⟩,
  ⟨273,274,9,.geometry,4677571841,75260041⟩,
  ⟨274,275,9,.geometry,4301315779,65409426⟩,
  ⟨275,277,9,.geometry,4314217354,62103655⟩,
  ⟨277,278,9,.geometry,4311368002,58542439⟩,
  ⟨278,279,9,.geometry,4309275718,55283061⟩,
  ⟨279,281,9,.geometry,4769468039,57589970⟩,
  ⟨281,282,9,.geometry,3981547859,45482925⟩,
  ⟨282,283,9,.geometry,4708932126,50657811⟩,
  ⟨283,284,9,.geometry,4394431290,44639274⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 72294241170 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,9,.geometry,4511729734,43310562⟩,
  ⟨286,287,9,.geometry,4996255736,45065383⟩,
  ⟨287,288,9,.geometry,4302332341,36459087⟩,
  ⟨288,290,9,.geometry,4884082757,39002346⟩,
  ⟨290,291,9,.geometry,3889804031,29255557⟩,
  ⟨291,320,9,.geometry,5233063483,37002841⟩,
  ⟨320,322,9,.geometry,4389731177,29114343⟩,
  ⟨322,323,9,.geometry,4459074995,27840894⟩,
  ⟨323,325,9,.geometry,5335568625,31255322⟩,
  ⟨325,326,9,.geometry,5248900794,28726579⟩,
  ⟨326,327,9,.geometry,4985094838,25587846⟩,
  ⟨327,328,8,.geometry,4704905135,22800167⟩,
  ⟨328,330,8,.geometry,4793860813,21940072⟩,
  ⟨330,331,8,.geometry,4865099070,20978472⟩,
  ⟨331,332,8,.geometry,4761485684,19334043⟩,
  ⟨332,334,8,.geometry,5457405651,20897502⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 77296965880 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,5105890029,18418494⟩,
  ⟨335,336,8,.geometry,4993821752,16953429⟩,
  ⟨336,340,8,.geometry,4883816863,15586377⟩,
  ⟨340,341,8,.geometry,5602895182,16832930⟩,
  ⟨341,345,8,.geometry,5408020509,15269766⟩,
  ⟨345,349,8,.geometry,4901271141,12984859⟩,
  ⟨349,352,8,.geometry,5354645335,13334573⟩,
  ⟨352,384,8,.geometry,5477689068,12813710⟩,
  ⟨384,389,8,.geometry,5060576156,11067359⟩,
  ⟨389,394,8,.geometry,5629628351,11570186⟩,
  ⟨394,397,8,.geometry,4811405681,9288455⟩,
  ⟨397,398,8,.off,958047246,0⟩,
  ⟨398,402,8,.off,5853397009,0⟩,
  ⟨402,407,8,.off,5825381091,0⟩,
  ⟨407,411,8,.off,5461152834,0⟩,
  ⟨411,418,8,.off,5920581351,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 26379 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 26379 81402339736 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨418,449,8,.off,3129613472,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 27042 26379 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 26379 27042 3129613472 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 168708751931 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 89719302849) (y := 78989449082) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 143898567814 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 75918753999) (y := 67979813815) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 215813299402 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 71914731588) (y := 143898567814) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 384522051333 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 168708751931) (y := 215813299402) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M1228_5821 (atoms : Atoms) : Ideal.Paid params 1228 5821 142638052322 [] :=
  Ideal.Paid.append (o := params) (a := 1228) (b := 2671) (c := 5821)
    (x := 70343811152) (y := 72294241170) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M569_5821 (atoms : Atoms) : Ideal.Paid params 569 5821 214061634825 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 5821)
    (x := 71423582503) (y := 142638052322) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1228_5821 atoms)

private theorem M12694_27042 (atoms : Atoms) : Ideal.Paid params 12694 27042 84531953208 [] :=
  Ideal.Paid.append (o := params) (a := 12694) (b := 26379) (c := 27042)
    (x := 81402339736) (y := 3129613472) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M5821_27042 (atoms : Atoms) : Ideal.Paid params 5821 27042 161828919088 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 27042)
    (x := 77296965880) (y := 84531953208) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M12694_27042 atoms)

private theorem M569_27042 (atoms : Atoms) : Ideal.Paid params 569 27042 375890553913 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 5821) (c := 27042)
    (x := 214061634825) (y := 161828919088) (xs := []) (ys := [])
    (by decide) (by decide) (M569_5821 atoms) (M5821_27042 atoms)

private theorem M19_27042 (atoms : Atoms) : Ideal.Paid params 19 27042 760412605246 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 27042)
    (x := 384522051333) (y := 375890553913) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_27042 atoms)

private theorem budget : ticks 239332208334 ≤ params.sharpMainLo - ticks 760412605246 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 239332208334 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 760412605246) (amount := 239332208334)
    valid logRange (M19_27042 atoms) budget

end Ideal.G028
