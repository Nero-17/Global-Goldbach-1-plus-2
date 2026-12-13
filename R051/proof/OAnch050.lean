import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G050 and Blocks.VerifiedGroups.V050. -/
namespace Ideal.G050

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨22080000000000,22808640000000,23,38923⟩
def heads : Array DesignQuote := #[
  ⟨1,4,91928761608779752536,30673633450194522668,6206063495087299128619200⟩,
  ⟨1,5,178099482763834916798,48586713352211009002,5764946236858054827810483⟩,
  ⟨1,6,305179282495753051716,72678799467619699050,5491149317957144572136106⟩,
  ⟨2,5,229230008630511360746,54946863070230345723,5658469657285478617270448⟩,
  ⟨2,6,417725506926860568553,86329975246881139338,5324779662374994243167301⟩,
  ⟨2,7,673688695034999467256,126664595610522755759,5056686845951186284486141⟩,
  ⟨3,7,968175238073112466481,158005776420361713029,5010895578843337289179489⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,6,.progression 5,22920906292,1144340063⟩,
  ⟨4,5,7,.geometry,0,0⟩,
  ⟨5,6,7,.geometry,0,0⟩,
  ⟨6,7,7,.geometry,0,0⟩,
  ⟨7,8,7,.geometry,0,0⟩,
  ⟨8,9,7,.geometry,0,0⟩,
  ⟨9,10,6,.progression 4,18044178196,754635097⟩,
  ⟨10,11,7,.geometry,0,0⟩,
  ⟨11,12,6,.progression 3,16852253136,668469008⟩,
  ⟨12,13,7,.geometry,0,0⟩,
  ⟨13,14,7,.geometry,0,0⟩,
  ⟨14,15,7,.geometry,0,0⟩,
  ⟨15,16,7,.geometry,0,0⟩,
  ⟨16,17,7,.geometry,0,0⟩,
  ⟨17,18,6,.progression 1,14071441649,485214906⟩,
  ⟨18,19,7,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74941438347 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,7,.geometry,0,0⟩,
  ⟨20,22,6,.progression 1,12681270876,404968987⟩,
  ⟨22,24,6,.progression 1,12085539742,373137148⟩,
  ⟨24,25,7,.geometry,0,0⟩,
  ⟨25,27,6,.progression 0,11049584449,319609124⟩,
  ⟨27,28,7,.geometry,0,0⟩,
  ⟨28,29,7,.geometry,0,0⟩,
  ⟨29,31,6,.progression 0,9794684509,258500169⟩,
  ⟨31,32,7,.geometry,0,0⟩,
  ⟨32,33,7,.geometry,0,0⟩,
  ⟨33,35,6,.progression 0,8799611571,215350493⟩,
  ⟨35,66,6,.progression 0,8514520018,203908890⟩,
  ⟨66,67,7,.geometry,0,0⟩,
  ⟨67,70,6,.progression 10,7756271879,173795130⟩,
  ⟨70,72,6,.progression 10,7321631976,156836222⟩,
  ⟨72,75,6,.progression 10,7124600571,149520547⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 87383342301 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,7,.geometry,0,0⟩,
  ⟨76,79,6,.progression 10,6590264599,130644888⟩,
  ⟨79,80,6,.progression 10,6278486586,120352993⟩,
  ⟨80,81,7,.geometry,0,0⟩,
  ⟨81,82,6,.progression 10,5861161691,107347715⟩,
  ⟨82,83,7,.geometry,0,0⟩,
  ⟨83,84,6,.progression 10,5388054183,93774766⟩,
  ⟨84,85,6,.progression 10,10263813466,173905521⟩,
  ⟨85,86,5,.progression 10,9707316085,159914687⟩,
  ⟨86,87,5,.progression 10,4643062009,74965538⟩,
  ⟨87,88,7,.geometry,0,0⟩,
  ⟨88,89,7,.geometry,0,0⟩,
  ⟨89,90,5,.progression 9,8160856448,123063610⟩,
  ⟨90,91,5,.progression 9,3848208605,55979543⟩,
  ⟨91,92,5,.progression 9,3793701213,54719264⟩,
  ⟨92,93,5,.progression 9,7049898111,97683858⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 72777175379 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,5,.progression 9,3373156292,45723884⟩,
  ⟨94,95,5,.progression 9,3253870806,43383116⟩,
  ⟨95,96,5,.progression 9,6250861646,81933959⟩,
  ⟨96,97,5,.progression 9,5916581280,75948895⟩,
  ⟨97,98,7,.geometry,0,0⟩,
  ⟨98,99,5,.progression 9,10965879873,137531209⟩,
  ⟨99,128,7,.geometry,0,0⟩,
  ⟨128,129,5,.progression 9,2543217172,31363429⟩,
  ⟨129,130,5,.progression 9,7142633271,87292904⟩,
  ⟨130,131,5,.progression 8,6821596173,82887443⟩,
  ⟨131,132,5,.progression 8,2160354930,25683521⟩,
  ⟨132,133,5,.progression 8,4181603973,49103283⟩,
  ⟨133,134,5,.progression 8,6008065889,69530687⟩,
  ⟨134,135,5,.progression 8,3877442989,44439417⟩,
  ⟨135,136,5,.progression 8,1871058652,21247260⟩,
  ⟨136,137,5,.progression 8,7066523563,79344564⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 72308260080 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 8,1673686366,18659363⟩,
  ⟨138,139,5,.progression 8,4844022366,53860879⟩,
  ⟨139,140,5,.progression 8,4656734708,51726335⟩,
  ⟨140,141,5,.progression 8,4449450674,49491567⟩,
  ⟨141,142,5,.progression 8,4274511899,47709765⟩,
  ⟨142,143,5,.progression 8,4085172416,45890906⟩,
  ⟨143,144,5,.progression 8,5223698767,59170821⟩,
  ⟨144,145,5,.progression 8,6242705947,71528275⟩,
  ⟨145,146,5,.progression 8,3568023070,41509998⟩,
  ⟨146,147,5,.progression 8,3457559887,40690360⟩,
  ⟨147,148,5,.progression 8,3318143079,39712699⟩,
  ⟨148,149,4,.progression 8,3170286519,38799738⟩,
  ⟨149,150,4,.progression 8,5088393658,63539710⟩,
  ⟨150,151,4,.progression 8,5836816881,74804371⟩,
  ⟨151,152,4,.progression 8,4636811316,61219057⟩,
  ⟨152,153,4,.progression 8,4467556858,60452432⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 69812340687 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,4,.progression 8,3420345666,47722691⟩,
  ⟨154,155,4,.progression 8,4908420034,70747197⟩,
  ⟨155,156,4,.progression 8,3158561173,46775453⟩,
  ⟨156,157,4,.progression 8,5269025023,81066565⟩,
  ⟨157,158,2,.progression 8,3617342136,57524018⟩,
  ⟨158,159,3,.progression 8,4177849478,68665011⟩,
  ⟨159,160,3,.progression 8,3989500924,68304805⟩,
  ⟨160,161,3,.progression 8,4452902711,79370082⟩,
  ⟨161,162,3,.progression 8,5476157817,101732695⟩,
  ⟨162,163,3,.progression 8,4653520916,90228088⟩,
  ⟨163,192,1,.progression 8,3352172381,67584568⟩,
  ⟨192,193,1,.progression 8,4272093216,90049557⟩,
  ⟨193,194,1,.progression 8,4098019858,90046596⟩,
  ⟨194,195,1,.progression 8,4451080544,101341461⟩,
  ⟨195,196,1,.progression 8,2824197454,67640775⟩,
  ⟨196,197,1,.progression 8,6297911719,158089386⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 69705989998 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,1,.progression 8,3878237292,101835768⟩,
  ⟨198,199,1,.progression 8,5380008152,147434670⟩,
  ⟨199,200,1,.progression 7,3954570392,113615429⟩,
  ⟨200,201,1,.progression 7,3807482724,113606917⟩,
  ⟨201,202,1,.progression 7,4016326561,125029265⟩,
  ⟨202,256,1,.progression 7,3861108835,125152344⟩,
  ⟨256,257,0,.progression 7,5049560612,170912991⟩,
  ⟨257,258,0,.geometry,3558822771,122014233⟩,
  ⟨258,260,0,.geometry,4630715156,149698361⟩,
  ⟨260,261,0,.geometry,5026265181,153814520⟩,
  ⟨261,262,0,.geometry,3685352091,106850061⟩,
  ⟨262,264,0,.geometry,3799817036,104107176⟩,
  ⟨264,265,0,.geometry,5995786934,155774165⟩,
  ⟨265,266,0,.geometry,3742633696,91713231⟩,
  ⟨266,267,0,.geometry,4309309156,99854760⟩,
  ⟨267,269,0,.geometry,3443504612,75324248⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 70096239340 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,0,.geometry,4642658555,96362490⟩,
  ⟨270,271,0,.geometry,4660116950,91046782⟩,
  ⟨271,273,0,.geometry,4489228110,83121611⟩,
  ⟨273,274,0,.geometry,4698412488,81879868⟩,
  ⟨274,275,10,.geometry,4328380732,71162786⟩,
  ⟨275,277,10,.geometry,4331143983,67566229⟩,
  ⟨277,278,10,.geometry,4317075680,63691758⟩,
  ⟨278,279,10,.geometry,4303755955,60145674⟩,
  ⟨279,281,10,.geometry,4749719554,62655477⟩,
  ⟨281,282,10,.geometry,3954347787,49483505⟩,
  ⟨282,283,10,.geometry,4662680978,55113545⟩,
  ⟨283,284,10,.geometry,4338391162,48565615⟩,
  ⟨284,286,10,.geometry,4440848087,47120016⟩,
  ⟨286,287,10,.geometry,4901101161,49029164⟩,
  ⟨287,288,10,.geometry,4205691068,39665870⟩,
  ⟨288,290,10,.geometry,4758146384,42432802⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 72790741826 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,10,.geometry,3776210136,31828715⟩,
  ⟨291,320,10,.geometry,5061481201,40257381⟩,
  ⟨320,322,10,.geometry,4229179747,31675037⟩,
  ⟨322,323,10,.geometry,4279805203,30289562⟩,
  ⟨323,325,10,.geometry,5100313085,34004267⟩,
  ⟨325,326,10,.geometry,4995393558,31253087⟩,
  ⟨326,327,10,.geometry,4724299995,27838272⟩,
  ⟨327,328,10,.geometry,4469608686,24805392⟩,
  ⟨328,330,10,.geometry,4567936429,23869624⟩,
  ⟨330,331,10,.geometry,4650795786,22823422⟩,
  ⟨331,332,10,.geometry,4566898030,21034341⟩,
  ⟨332,334,10,.geometry,5251713989,22735258⟩,
  ⟨334,335,10,.geometry,4930310848,20038205⟩,
  ⟨335,336,10,.geometry,4839211109,18444265⟩,
  ⟨336,340,10,.geometry,4749988756,16956959⟩,
  ⟨340,341,9,.geometry,5433189070,18313082⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 76042502497 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,9,.geometry,5224582645,16612421⟩,
  ⟨345,349,9,.geometry,4716439658,14126560⟩,
  ⟨349,352,9,.geometry,5132676961,14506975⟩,
  ⟨352,384,9,.geometry,5229599986,13940267⟩,
  ⟨384,389,9,.geometry,4810197558,12040328⟩,
  ⟨389,394,9,.geometry,5329083985,12587306⟩,
  ⟨394,398,9,.geometry,5437179704,12057356⟩,
  ⟨398,402,9,.geometry,5490922062,11450656⟩,
  ⟨402,407,9,.geometry,5439096349,10649539⟩,
  ⟨407,411,9,.geometry,5075826344,9353858⟩,
  ⟨411,418,9,.geometry,5476043110,9464038⟩,
  ⟨418,452,9,.geometry,5256241234,8537491⟩,
  ⟨452,455,9,.geometry,2792635406,4320916⟩,
  ⟨455,458,9,.off,3073559551,0⟩,
  ⟨458,463,9,.off,5358164522,0⟩,
  ⟨463,470,9,.off,5539328151,0⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 32061 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 32061 79531224937 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨470,475,9,.off,6303465564,0⟩,
  ⟨475,482,9,.off,5748351443,0⟩,
  ⟨482,516,9,.off,5928503458,0⟩,
  ⟨516,521,9,.off,5726137374,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 38923 32061 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 32061 38923 23706457839 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private theorem M23_75 (atoms : Atoms) : Ideal.Paid params 23 75 162324780648 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 75)
    (x := 74941438347) (y := 87383342301) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (L01 atoms)

private theorem M152_689 (atoms : Atoms) : Ideal.Paid params 152 689 142120600767 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 689)
    (x := 72308260080) (y := 69812340687) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (L04 atoms)

private theorem M75_689 (atoms : Atoms) : Ideal.Paid params 75 689 214897776146 [] :=
  Ideal.Paid.append (o := params) (a := 75) (b := 152) (c := 689)
    (x := 72777175379) (y := 142120600767) (xs := []) (ys := [])
    (by decide) (by decide) (L02 atoms) (M152_689 atoms)

private theorem M23_689 (atoms : Atoms) : Ideal.Paid params 23 689 377222556794 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 75) (c := 689)
    (x := 162324780648) (y := 214897776146) (xs := []) (ys := [])
    (by decide) (by decide) (M23_75 atoms) (M75_689 atoms)

private theorem M1491_7073 (atoms : Atoms) : Ideal.Paid params 1491 7073 142886981166 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 7073)
    (x := 70096239340) (y := 72790741826) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (L07 atoms)

private theorem M689_7073 (atoms : Atoms) : Ideal.Paid params 689 7073 212592971164 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 1491) (c := 7073)
    (x := 69705989998) (y := 142886981166) (xs := []) (ys := [])
    (by decide) (by decide) (L05 atoms) (M1491_7073 atoms)

private theorem M15427_38923 (atoms : Atoms) : Ideal.Paid params 15427 38923 103237682776 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 32061) (c := 38923)
    (x := 79531224937) (y := 23706457839) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M7073_38923 (atoms : Atoms) : Ideal.Paid params 7073 38923 179280185273 [] :=
  Ideal.Paid.append (o := params) (a := 7073) (b := 15427) (c := 38923)
    (x := 76042502497) (y := 103237682776) (xs := []) (ys := [])
    (by decide) (by decide) (L08 atoms) (M15427_38923 atoms)

private theorem M689_38923 (atoms : Atoms) : Ideal.Paid params 689 38923 391873156437 [] :=
  Ideal.Paid.append (o := params) (a := 689) (b := 7073) (c := 38923)
    (x := 212592971164) (y := 179280185273) (xs := []) (ys := [])
    (by decide) (by decide) (M689_7073 atoms) (M7073_38923 atoms)

private theorem M23_38923 (atoms : Atoms) : Ideal.Paid params 23 38923 769095713231 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 689) (c := 38923)
    (x := 377222556794) (y := 391873156437) (xs := []) (ys := [])
    (by decide) (by decide) (M23_689 atoms) (M689_38923 atoms)

private theorem budget : ticks 230544398592 ≤ params.sharpMainLo - ticks 769095713231 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 230544398592 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 769095713231) (amount := 230544398592)
    valid logRange (M23_38923 atoms) budget

end Ideal.G050
