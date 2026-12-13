import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G160 and Blocks.VerifiedGroups.V160. -/
namespace Ideal.G160

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨398256156338959,403433486371365,29,124373⟩
def heads : Array DesignQuote := #[
  ⟨1,4,22676130841527535675,7566358188597040964,6501588014232442775167824⟩,
  ⟨1,5,43931941850892557673,11985031933906336540,6039465336750234832815209⟩,
  ⟨2,5,56544411673185555728,13553909353589187554,5927918483564874295005958⟩,
  ⟨2,6,103040811135601980853,21295276811312242752,5578338613314324752407320⟩,
  ⟨2,7,166179503651919123928,31244739941199690319,5297479572258327683994739⟩,
  ⟨2,8,248741062381718363072,43586786270666767696,5089415717859010706814820⟩,
  ⟨3,8,375286252740500141440,56837767480361496051,5021796474200514958719141⟩,
  ⟨4,8,555347351302512194310,73312635321018438920,5005687672012288176507104⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,7,.progression 5,17956795578,680479185⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16765496592,601559480⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13985959955,436577671⟩,
  ⟨18,19,8,.geometry,0,0⟩,
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12596300659,362552740⟩,
  ⟨22,24,7,.progression 4,12000758531,333170079⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 3,10965078956,284542328⟩,
  ⟨27,28,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86969271754 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,7,.progression 3,9710405996,229459013⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,7,.progression 2,8715409877,189842510⟩,
  ⟨35,66,7,.progression 2,8430309450,178804599⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 1,7671600139,151067043⟩,
  ⟨70,72,6,.progression 1,7235406160,136056540⟩,
  ⟨72,75,6,.progression 1,7037643601,129578738⟩,
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 1,6501308226,112859680⟩,
  ⟨79,80,6,.progression 1,6188328807,103738477⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5769347929,92036038⟩,
  ⟨82,83,8,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68583202823 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,6,.progression 0,5294305908,78974968⟩,
  ⟨84,85,6,.progression 0,10074146825,144793167⟩,
  ⟨85,86,6,.progression 0,9517609369,131280971⟩,
  ⟨86,87,6,.progression 0,4549339420,60810382⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7979288964,97467106⟩,
  ⟨90,91,6,.progression 11,3758603346,43825227⟩,
  ⟨91,92,6,.progression 11,3704362470,42709734⟩,
  ⟨92,93,6,.progression 11,6873863961,75003437⟩,
  ⟨93,94,6,.progression 11,3285863855,34733229⟩,
  ⟨94,95,6,.progression 11,3167135350,32651535⟩,
  ⟨95,96,6,.progression 11,6078566769,60998782⟩,
  ⟨96,97,6,.progression 11,5745789009,55657688⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 11,10628014488,98447780⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 81614243740 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 11,2459559954,21895664⟩,
  ⟨129,130,6,.progression 11,6893554466,59540403⟩,
  ⟨130,131,6,.progression 10,6573703371,55627979⟩,
  ⟨131,132,6,.progression 10,2078124118,16980746⟩,
  ⟨132,133,6,.progression 10,4017606111,32140008⟩,
  ⟨133,134,6,.progression 10,5762917462,44885053⟩,
  ⟨134,135,6,.progression 10,3714400802,28376653⟩,
  ⟨135,136,6,.progression 10,1789734665,13400925⟩,
  ⟨136,137,6,.progression 10,6742361791,49016861⟩,
  ⟨137,138,6,.progression 10,1592874647,11293764⟩,
  ⟨138,139,5,.progression 10,4599972081,32145862⟩,
  ⟨139,140,5,.progression 10,4410359130,30389384⟩,
  ⟨140,141,5,.progression 10,4200444648,28541509⟩,
  ⟨141,142,5,.progression 10,4023230600,27060002⟩,
  ⟨142,143,5,.progression 10,3831369823,25538375⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 63167046857 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,5,.progression 10,4882244393,32351678⟩,
  ⟨144,145,5,.progression 10,5811863510,38371357⟩,
  ⟨145,146,5,.progression 9,3306955014,21433641⟩,
  ⟨146,147,5,.progression 9,3194849076,20447516⟩,
  ⟨147,148,5,.progression 9,3053314631,19255992⟩,
  ⟨148,149,5,.progression 9,2911320700,18123110⟩,
  ⟨149,150,5,.progression 9,4664598641,28780922⟩,
  ⟨150,151,5,.progression 9,5338978304,32672893⟩,
  ⟨151,152,5,.progression 9,4230933937,25742974⟩,
  ⟨152,153,5,.progression 9,4068335076,24694794⟩,
  ⟨153,154,5,.progression 9,3106977247,18853021⟩,
  ⟨154,155,5,.progression 9,4446991705,27048455⟩,
  ⟨155,156,5,.progression 9,2855328851,17434418⟩,
  ⟨156,157,5,.progression 9,4748267606,29228702⟩,
  ⟨157,158,5,.progression 9,3255490860,20217475⟩,
  ⟨158,159,5,.progression 9,3759484004,23584840⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 64034175343 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 9,3589897379,22851053⟩,
  ⟨160,161,5,.progression 9,4006762001,25924256⟩,
  ⟨161,162,5,.progression 9,4927327180,32480749⟩,
  ⟨162,163,5,.progression 9,4186972720,28189742⟩,
  ⟨163,192,5,.progression 9,3017200626,20736114⟩,
  ⟨192,193,5,.progression 9,3848631639,27112670⟩,
  ⟨193,194,4,.progression 9,3691294564,26675075⟩,
  ⟨194,195,4,.progression 9,4005942942,29635743⟩,
  ⟨195,196,4,.progression 9,2538596472,19448743⟩,
  ⟨196,197,4,.progression 9,5654201519,44810171⟩,
  ⟨197,198,4,.progression 9,3477642983,28505024⟩,
  ⟨198,199,4,.progression 9,4818544368,40819796⟩,
  ⟨199,200,4,.progression 9,3536872556,31138409⟩,
  ⟨200,201,4,.progression 9,3401110874,30954209⟩,
  ⟨201,202,4,.progression 9,3582520531,33861647⟩,
  ⟨202,256,4,.progression 9,3439190361,33717107⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 62199569223 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,3,.progression 9,4497708804,45818387⟩,
  ⟨257,258,3,.progression 9,3168407394,33517211⟩,
  ⟨258,260,3,.progression 9,4120309001,45609993⟩,
  ⟨260,261,3,.progression 9,4469722673,51629703⟩,
  ⟨261,262,3,.progression 9,3275375572,39460292⟩,
  ⟨262,264,3,.progression 9,3374959173,42497473⟩,
  ⟨264,265,3,.progression 9,5322090027,69855222⟩,
  ⟨265,266,3,.progression 9,3319742015,45607930⟩,
  ⟨266,267,3,.progression 9,3819682158,54811074⟩,
  ⟨267,269,3,.progression 9,3049940307,45763962⟩,
  ⟨269,270,2,.progression 9,4100916150,64201844⟩,
  ⟨270,271,2,.progression 8,4099911292,67348525⟩,
  ⟨271,273,2,.progression 8,3935101000,67346893⟩,
  ⟨273,274,2,.progression 8,4100893782,73507858⟩,
  ⟨274,275,2,.progression 8,3762560932,70515282⟩,
  ⟨275,277,2,.progression 8,3765322580,73682550⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 63073817059 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,1,.geometry,3751606882,72956792⟩,
  ⟨278,279,1,.geometry,3737053389,68894859⟩,
  ⟨279,281,1,.geometry,4120653408,71769740⟩,
  ⟨281,282,1,.geometry,3427745270,56681678⟩,
  ⟨282,283,1,.geometry,4037944708,63130683⟩,
  ⟨283,284,1,.geometry,3753604102,55630239⟩,
  ⟨284,286,1,.geometry,3838600002,53974341⟩,
  ⟨286,287,1,.geometry,4231849947,56161185⟩,
  ⟨287,288,1,.geometry,3627324962,45435845⟩,
  ⟨288,290,1,.geometry,4099279895,48605249⟩,
  ⟨290,291,1,.geometry,3249580567,36458633⟩,
  ⟨291,320,1,.geometry,4350304966,46113343⟩,
  ⟨320,322,0,.geometry,3617745345,36282566⟩,
  ⟨322,323,0,.geometry,3643971428,34695538⟩,
  ⟨323,325,0,.geometry,4320590960,38950567⟩,
  ⟨325,326,0,.geometry,4208215163,35799171⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 62837611423 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,0,.geometry,3958419670,31887612⟩,
  ⟨327,328,0,.geometry,3724314713,28413548⟩,
  ⟨328,330,0,.geometry,3784566881,27341640⟩,
  ⟨330,331,0,.geometry,3829759970,26143233⟩,
  ⟨331,332,0,.geometry,3736988960,24093892⟩,
  ⟨332,334,0,.geometry,4270311519,26042184⟩,
  ⟨334,335,0,.geometry,3982710779,22952805⟩,
  ⟨335,336,0,.geometry,3882524075,21126991⟩,
  ⟨336,340,0,.geometry,3783994229,19423324⟩,
  ⟨340,341,0,.geometry,4326242873,20976657⟩,
  ⟨341,345,11,.geometry,4153012806,19028602⟩,
  ⟨345,349,11,.geometry,3732364082,16181152⟩,
  ⟨349,352,11,.geometry,4043637493,16616855⟩,
  ⟨352,384,11,.geometry,4100910744,15967684⟩,
  ⟨384,389,11,.geometry,3752710646,13791383⟩,
  ⟨389,394,11,.geometry,4137353866,14417865⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 63544228733 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,11,.geometry,4198421413,13810794⟩,
  ⟨398,402,11,.geometry,4216980264,13115813⟩,
  ⟨402,407,11,.geometry,4153430976,12198145⟩,
  ⟨407,411,11,.geometry,3854356505,10714002⟩,
  ⟨411,418,11,.geometry,4133100927,10840146⟩,
  ⟨418,452,11,.geometry,3943500784,9778820⟩,
  ⟨452,458,11,.geometry,4373842543,10226795⟩,
  ⟨458,463,11,.geometry,3968146520,8748812⟩,
  ⟨463,470,11,.geometry,4075171157,8475526⟩,
  ⟨470,475,11,.geometry,4605098804,9018263⟩,
  ⟨475,482,11,.geometry,4170049607,7692391⟩,
  ⟨482,516,11,.geometry,4269468582,7410472⟩,
  ⟨516,522,11,.geometry,4190580901,6851547⟩,
  ⟨522,528,11,.geometry,4254770338,6547389⟩,
  ⟨528,533,11,.geometry,4717601451,6818627⟩,
  ⟨533,540,11,.geometry,4179469825,5676401⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 67451914540 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,11,.geometry,4313951870,5506480⟩,
  ⟨546,581,11,.geometry,4558298957,5461343⟩,
  ⟨581,589,11,.geometry,4605510326,5177086⟩,
  ⟨589,596,11,.geometry,4550510507,4795225⟩,
  ⟨596,604,10,.geometry,4766672263,4715647⟩,
  ⟨604,611,10,.geometry,4710614393,4401209⟩,
  ⟨611,647,10,.geometry,4545168653,4001582⟩,
  ⟨647,654,10,.geometry,4655341602,3865567⟩,
  ⟨654,662,10,.geometry,4610712065,3610355⟩,
  ⟨662,674,10,.geometry,4929382241,3634413⟩,
  ⟨674,704,10,.geometry,569336555,405187⟩,
  ⟨704,716,10,.off,4208176907,0⟩,
  ⟨716,728,10,.off,4931647637,0⟩,
  ⟨728,769,10,.off,4880942031,0⟩,
  ⟨769,782,10,.off,4853755330,0⟩,
  ⟨782,795,10,.off,5107559106,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 93770 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 93770 70843154537 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨795,837,10,.off,4996607117,0⟩,
  ⟨837,852,10,.off,5067454785,0⟩,
  ⟨852,866,10,.off,5129734921,0⟩,
  ⟨866,910,10,.off,5163956782,0⟩,
  ⟨910,924,10,.off,5204576766,0⟩,
  ⟨924,964,10,.off,4354836146,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 124373 93770 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 93770 124373 29917166517 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 150197446563 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68583202823) (y := 81614243740) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 237166718317 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86969271754) (y := 150197446563) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 126233744566 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 64034175343) (y := 62199569223) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 189400791423 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 63167046857) (y := 126233744566) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 426567509740 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 237166718317) (y := 189400791423) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 126381840156 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 62837611423) (y := 63544228733) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 189455657215 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 63073817059) (y := 126381840156) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_124373 (atoms : Atoms) : Ideal.Paid params 45110 124373 100760321054 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 93770) (c := 124373)
    (x := 70843154537) (y := 29917166517) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_124373 (atoms : Atoms) : Ideal.Paid params 20670 124373 168212235594 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 124373)
    (x := 67451914540) (y := 100760321054) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_124373 atoms)

private theorem M1996_124373 (atoms : Atoms) : Ideal.Paid params 1996 124373 357667892809 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 124373)
    (x := 189455657215) (y := 168212235594) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_124373 atoms)

private theorem M29_124373 (atoms : Atoms) : Ideal.Paid params 29 124373 784235402549 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 124373)
    (x := 426567509740) (y := 357667892809) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_124373 atoms)

private theorem budget : ticks 215572879128 ≤ params.sharpMainLo - ticks 784235402549 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 215572879128 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 784235402549) (amount := 215572879128)
    valid logRange (M29_124373 atoms) budget

end Ideal.G160
