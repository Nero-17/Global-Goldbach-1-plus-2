import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G014 and Blocks.VerifiedGroups.V014. -/
namespace Ideal.G014

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨5004900316800,5255145332640,19,19722⟩
def heads : Array DesignQuote := #[
  ⟨1,4,182362399324991612196,60847612404855197870,5861285192270455784431433⟩,
  ⟨1,5,353302148636588569947,96381979229212892165,5444674234976722407596846⟩,
  ⟨1,6,605394746525425990985,144173706295231049547,5186088123553025828871930⟩,
  ⟨2,5,454730880401625584699,108998675764602815082,5344112969423062626981601⟩,
  ⟨2,6,828655270079404216287,171253688653231730620,5028961146125432421660609⟩,
  ⟨3,6,1107409280814564563104,201378047944218113030,5003371895515795781057623⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3584,0,5,.progression 4,27963251856,1651369843⟩,
  ⟨0,1,6,.geometry,0,0⟩,
  ⟨1,2,6,.geometry,0,0⟩,
  ⟨2,3,6,.geometry,0,0⟩,
  ⟨3,4,5,.progression 3,22913612335,1168421364⟩,
  ⟨4,5,6,.geometry,0,0⟩,
  ⟨5,6,6,.geometry,0,0⟩,
  ⟨6,7,6,.geometry,0,0⟩,
  ⟨7,8,6,.geometry,0,0⟩,
  ⟨8,9,6,.geometry,0,0⟩,
  ⟨9,10,5,.progression 1,18045314432,769606831⟩,
  ⟨10,11,6,.geometry,0,0⟩,
  ⟨11,12,5,.progression 1,16855495112,685870706⟩,
  ⟨12,13,6,.geometry,0,0⟩,
  ⟨13,14,6,.geometry,0,0⟩,
  ⟨14,15,6,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 35 19 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 19 35 90052942479 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨15,16,6,.geometry,0,0⟩,
  ⟨16,17,6,.geometry,0,0⟩,
  ⟨17,18,5,.progression 0,14079692266,501605492⟩,
  ⟨18,19,6,.geometry,0,0⟩,
  ⟨19,20,6,.geometry,0,0⟩,
  ⟨20,22,5,.progression 0,12692090312,420262867⟩,
  ⟨22,24,5,.progression 0,12097475566,388011838⟩,
  ⟨24,25,6,.geometry,0,0⟩,
  ⟨25,27,5,.progression 9,11063488952,333878485⟩,
  ⟨27,28,6,.geometry,0,0⟩,
  ⟨28,29,6,.geometry,0,0⟩,
  ⟨29,31,5,.progression 9,9811028971,270321858⟩,
  ⟨31,32,6,.geometry,0,0⟩,
  ⟨32,33,6,.geometry,0,0⟩,
  ⟨33,35,5,.progression 9,8817944023,225462044⟩,
  ⟨35,66,5,.progression 9,8533437968,213571294⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 63 35 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 35 63 79448271936 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨66,67,6,.geometry,0,0⟩,
  ⟨67,70,4,.progression 9,7775185440,183779671⟩,
  ⟨70,72,4,.progression 9,7339054551,167985127⟩,
  ⟨72,75,4,.progression 9,7141350581,161184085⟩,
  ⟨75,76,6,.geometry,0,0⟩,
  ⟨76,79,4,.progression 9,6605192726,143660987⟩,
  ⟨79,80,4,.progression 9,6292356012,134131002⟩,
  ⟨80,81,6,.geometry,0,0⟩,
  ⟨81,82,4,.progression 8,5873619989,120698192⟩,
  ⟨82,83,6,.geometry,0,0⟩,
  ⟨83,84,4,.progression 8,5398919873,105333569⟩,
  ⟨84,85,4,.progression 8,10283829735,195224994⟩,
  ⟨85,86,4,.progression 8,9727838879,179392561⟩,
  ⟨86,87,4,.progression 8,4654689771,84048379⟩,
  ⟨87,88,6,.geometry,0,0⟩,
  ⟨88,89,6,.geometry,0,0⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 127 63 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 63 127 72567476124 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨89,90,4,.progression 8,8191520704,140614366⟩,
  ⟨90,91,4,.progression 8,3865092310,65200886⟩,
  ⟨91,92,4,.progression 8,3810955743,64044935⟩,
  ⟨92,93,4,.progression 8,7088053952,117334780⟩,
  ⟨93,94,4,.progression 8,3393278423,55826942⟩,
  ⟨94,95,4,.progression 8,3274821713,53702092⟩,
  ⟨95,96,4,.progression 7,6294563602,102423093⟩,
  ⟨96,97,4,.progression 7,5962644021,94902223⟩,
  ⟨97,98,6,.geometry,0,0⟩,
  ⟨98,99,4,.progression 7,11064248119,171757714⟩,
  ⟨99,128,6,.geometry,0,0⟩,
  ⟨128,129,4,.progression 7,2569263222,39148245⟩,
  ⟨129,130,4,.progression 7,7224405487,108914128⟩,
  ⟨130,131,4,.progression 7,6905804475,103645495⟩,
  ⟨131,132,4,.progression 7,2189298323,32793979⟩,
  ⟨132,133,4,.progression 7,4240579243,63557008⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 266 127 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 127 266 77288395223 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨133,134,4,.progression 7,6098618833,91651615⟩,
  ⟨134,135,4,.progression 7,3938836606,59399470⟩,
  ⟨135,136,4,.progression 7,1902303613,28839651⟩,
  ⟨136,137,4,.progression 7,7194941651,110407437⟩,
  ⟨137,138,4,.progression 7,1706571455,26580057⟩,
  ⟨138,139,4,.progression 7,4944193460,77920357⟩,
  ⟨139,140,4,.progression 7,4758533486,76102740⟩,
  ⟨140,141,4,.progression 7,4553081626,74222093⟩,
  ⟨141,142,4,.progression 7,4379718970,72743080⟩,
  ⟨142,143,2,.progression 7,4189808365,71256581⟩,
  ⟨143,144,3,.progression 7,5357392033,93390431⟩,
  ⟨144,145,3,.progression 7,6392871525,114825153⟩,
  ⟨145,146,3,.progression 7,3647608649,67818824⟩,
  ⟨146,147,3,.progression 7,3530591670,67210103⟩,
  ⟨147,148,3,.progression 7,3382890115,66503847⟩,
  ⟨148,149,3,.progression 7,3234755797,65870554⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 569 266 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 266 569 70377459847 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨149,150,1,.progression 7,5191799925,109037050⟩,
  ⟨150,151,1,.progression 7,5955088803,129938364⟩,
  ⟨151,152,1,.progression 7,4730475145,107632659⟩,
  ⟨152,153,1,.progression 7,4557581686,107226587⟩,
  ⟨153,154,1,.progression 7,3489068232,85480013⟩,
  ⟨154,155,1,.progression 7,5006751488,127889505⟩,
  ⟨155,156,1,.progression 7,3221688247,85138490⟩,
  ⟨156,157,1,.progression 7,5373995554,148834114⟩,
  ⟨157,158,1,.progression 7,3694061561,106289702⟩,
  ⟨158,159,1,.progression 7,4276769623,127586813⟩,
  ⟨159,160,1,.progression 7,4096877479,127709102⟩,
  ⟨160,161,1,.progression 7,4587297897,149213470⟩,
  ⟨161,162,0,.progression 7,5647403415,192224709⟩,
  ⟨162,163,0,.progression 7,4798222707,171288382⟩,
  ⟨163,192,0,.progression 7,3457269731,128794068⟩,
  ⟨192,193,0,.progression 6,4409387067,171735921⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1228 569 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 569 1228 74569757509 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨193,194,0,.progression 6,4232834412,171781767⟩,
  ⟨194,195,0,.progression 6,4600496814,193377315⟩,
  ⟨195,196,0,.progression 6,2921802848,129115354⟩,
  ⟨196,197,0,.geometry,6521613701,300988524⟩,
  ⟨197,198,0,.geometry,4019710010,175246743⟩,
  ⟨198,199,0,.geometry,5581350203,230483176⟩,
  ⟨199,200,0,.geometry,4106986080,159421311⟩,
  ⟨200,201,0,.geometry,3957953837,145800613⟩,
  ⟨201,202,0,.geometry,4179601093,145181761⟩,
  ⟨202,256,0,.geometry,4022386372,132098577⟩,
  ⟨256,257,9,.geometry,5274253020,163577625⟩,
  ⟨257,258,9,.geometry,3717784873,109736202⟩,
  ⟨258,260,9,.geometry,4838538741,134634557⟩,
  ⟨260,261,9,.geometry,5252886345,138336539⟩,
  ⟨261,262,9,.geometry,3852305606,96098016⟩,
  ⟨262,264,9,.geometry,3972850152,93631159⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 2671 1228 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1228 2671 73572863346 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨264,265,9,.geometry,6270202429,140099070⟩,
  ⟨265,266,9,.geometry,3914920552,82484420⟩,
  ⟨266,267,9,.geometry,4508825559,89806716⟩,
  ⟨267,269,9,.geometry,3603916807,67744646⟩,
  ⟨269,270,9,.geometry,4860186407,86665913⟩,
  ⟨270,271,9,.geometry,4879972148,81885133⟩,
  ⟨271,273,9,.geometry,4702362531,74757465⟩,
  ⟨273,274,9,.geometry,4923122621,73640706⟩,
  ⟨274,275,9,.geometry,4537749367,64002060⟩,
  ⟨275,277,9,.geometry,4562053605,60767435⟩,
  ⟨277,278,9,.geometry,4570768164,57282863⟩,
  ⟨278,279,9,.geometry,4580295274,54093633⟩,
  ⟨279,281,9,.geometry,5083701932,56350933⟩,
  ⟨281,282,9,.geometry,4255081022,44504388⟩,
  ⟨282,283,9,.geometry,5047171796,49567967⟩,
  ⟨283,284,9,.geometry,4723555858,43678935⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 5821 2671 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 2671 5821 76151218355 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨284,286,9,.geometry,4863604113,42378834⟩,
  ⟨286,287,9,.geometry,5403352298,44095936⟩,
  ⟨287,288,9,.geometry,4668272302,35674806⟩,
  ⟨288,290,9,.geometry,5316484341,38163388⟩,
  ⟨290,291,8,.geometry,4247800350,28626283⟩,
  ⟨291,320,8,.geometry,5692103011,36206962⟩,
  ⟨320,322,8,.geometry,4754804986,28488168⟩,
  ⟨322,323,8,.geometry,4810469730,27242140⟩,
  ⟨323,325,8,.geometry,5731122946,30583178⟩,
  ⟨325,326,8,.geometry,5611549944,28108861⟩,
  ⟨326,327,8,.geometry,5305511116,25037662⟩,
  ⟨327,328,8,.geometry,5018049652,22309963⟩,
  ⟨328,330,8,.geometry,5126959406,21468403⟩,
  ⟨330,331,8,.geometry,5218377502,20527521⟩,
  ⟨331,332,8,.geometry,5122667946,18918488⟩,
  ⟨332,334,8,.geometry,5889053687,20448398⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 12694 5821 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 5821 12694 83248462321 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨334,335,8,.geometry,5526954190,18022719⟩,
  ⟨335,336,8,.geometry,5423143853,16589190⟩,
  ⟨336,340,8,.geometry,5321474730,15251564⟩,
  ⟨340,341,8,.geometry,6125340526,16471404⟩,
  ⟨341,345,8,.geometry,5932839599,14941879⟩,
  ⟨345,349,8,.geometry,5396357155,12706098⟩,
  ⟨349,350,8,.geometry,2605235224,5846419⟩,
  ⟨350,352,8,.off,3310076550,0⟩,
  ⟨352,384,8,.off,6074446128,0⟩,
  ⟨384,389,8,.off,5634054873,0⟩,
  ⟨389,390,8,.off,315474635,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 19722 12694 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 12694 19722 51765226736 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private theorem M19_63 (atoms : Atoms) : Ideal.Paid params 19 63 169501214415 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 35) (c := 63)
    (x := 90052942479) (y := 79448271936) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M127_569 (atoms : Atoms) : Ideal.Paid params 127 569 147665855070 [] :=
  Ideal.Paid.append (o := params) (a := 127) (b := 266) (c := 569)
    (x := 77288395223) (y := 70377459847) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M63_569 (atoms : Atoms) : Ideal.Paid params 63 569 220233331194 [] :=
  Ideal.Paid.append (o := params) (a := 63) (b := 127) (c := 569)
    (x := 72567476124) (y := 147665855070) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M127_569 atoms)

private theorem M19_569 (atoms : Atoms) : Ideal.Paid params 19 569 389734545609 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 63) (c := 569)
    (x := 169501214415) (y := 220233331194) (xs := []) (ys := [])
    (by decide) (by decide) (M19_63 atoms) (M63_569 atoms)

private theorem M569_2671 (atoms : Atoms) : Ideal.Paid params 569 2671 148142620855 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 1228) (c := 2671)
    (x := 74569757509) (y := 73572863346) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (L06 atoms)

private theorem M5821_19722 (atoms : Atoms) : Ideal.Paid params 5821 19722 135013689057 [] :=
  Ideal.Paid.append (o := params) (a := 5821) (b := 12694) (c := 19722)
    (x := 83248462321) (y := 51765226736) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (L09 atoms)

private theorem M2671_19722 (atoms : Atoms) : Ideal.Paid params 2671 19722 211164907412 [] :=
  Ideal.Paid.append (o := params) (a := 2671) (b := 5821) (c := 19722)
    (x := 76151218355) (y := 135013689057) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (M5821_19722 atoms)

private theorem M569_19722 (atoms : Atoms) : Ideal.Paid params 569 19722 359307528267 [] :=
  Ideal.Paid.append (o := params) (a := 569) (b := 2671) (c := 19722)
    (x := 148142620855) (y := 211164907412) (xs := []) (ys := [])
    (by decide) (by decide) (M569_2671 atoms) (M2671_19722 atoms)

private theorem M19_19722 (atoms : Atoms) : Ideal.Paid params 19 19722 749042073876 [] :=
  Ideal.Paid.append (o := params) (a := 19) (b := 569) (c := 19722)
    (x := 389734545609) (y := 359307528267) (xs := []) (ys := [])
    (by decide) (by decide) (M19_569 atoms) (M569_19722 atoms)

private theorem budget : ticks 250607598721 ≤ params.sharpMainLo - ticks 749042073876 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 250607598721 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 749042073876) (amount := 250607598721)
    valid logRange (M19_19722 atoms) budget

end Ideal.G014
