import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G097 and Blocks.VerifiedGroups.V097. -/
namespace Ideal.G097

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨100000000000000,102500000000000,23,75606⟩
def heads : Array DesignQuote := #[
  ⟨1,4,43196456167005156018,14413344046992324957,6206061963595978302907025⟩,
  ⟨1,5,83687289558224481038,22830585649238498980,5764944814222734747063143⟩,
  ⟨1,6,143400908104114761033,34151302725517903818,5491147962887618057229010⟩,
  ⟨2,5,107713128677967880875,25819179296777589981,5658468260925744923238758⟩,
  ⟨2,6,196285492704149717832,40565902856667867336,5324778348361071457503408⟩,
  ⟨2,7,316560275594831813298,59518882823972735586,5056685598095436365374152⟩,
  ⟨3,7,454937189245926839808,74245903102958878638,5010894342287653539354439⟩,
  ⟨4,7,619888795660034453504,89551411709290404811,5001783625301675987464704⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22824171480,1067476953⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17954579487,693768320⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16764327743,615581788⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 4,13987270333,448275824⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74355451928 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12598874800,374064889⟩,
  ⟨22,24,6,.progression 3,12003457037,343278705⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,6,.progression 3,10966708320,292161716⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,6,.progression 1,9710741233,235502026⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8714719874,195294523⟩,
  ⟨35,66,6,.progression 1,8429325994,184626935⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 0,7670253397,156790323⟩,
  ⟨70,72,6,.progression 0,7235111476,141390521⟩,
  ⟨72,75,6,.progression 0,7037830500,134746088⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86424878357 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6502804040,117599707⟩,
  ⟨79,80,6,.progression 0,6190594439,108248086⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5772652355,96427792⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 11,5298797982,83030384⟩,
  ⟨84,85,6,.progression 11,10084430168,152220384⟩,
  ⟨85,86,6,.progression 11,9529306498,138007277⟩,
  ⟨86,87,6,.progression 11,4555724675,63923491⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7994969272,103031831⟩,
  ⟨90,91,6,.progression 11,3767052834,46882393⟩,
  ⟨91,92,6,.progression 11,3712957573,45830504⟩,
  ⟨92,93,6,.progression 11,6892486202,81848719⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 71338826606 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3295584989,38320950⟩,
  ⟨94,95,6,.progression 11,3177181889,36366165⟩,
  ⟨95,96,6,.progression 11,6099366606,68696133⟩,
  ⟨96,97,6,.progression 10,5767515683,62731772⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 10,10673918476,110723573⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 10,2471606667,24569338⟩,
  ⟨129,130,5,.progression 10,6926750278,66666902⟩,
  ⟨130,131,5,.progression 10,6604711126,62296395⟩,
  ⟨131,132,5,.progression 10,2087686900,19302638⟩,
  ⟨132,133,5,.progression 10,4035784900,36902806⟩,
  ⟨133,134,5,.progression 10,5788387372,52251853⟩,
  ⟨134,135,5,.progression 10,3730510958,33394164⟩,
  ⟨135,136,5,.progression 10,1797329967,15965211⟩,
  ⟨136,137,5,.progression 10,6769906769,59610986⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69914041466 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 10,1599130425,14016270⟩,
  ⟨138,139,5,.progression 9,4619546263,40062420⟩,
  ⟨139,140,5,.progression 9,4431367810,37826707⟩,
  ⟨140,141,5,.progression 9,4223052345,35474638⟩,
  ⟨141,142,5,.progression 9,4047198837,33588882⟩,
  ⟨142,143,5,.progression 9,3856822323,31652036⟩,
  ⟨143,144,5,.progression 9,4917946470,40039446⟩,
  ⟨144,145,5,.progression 9,5858780993,47416619⟩,
  ⟨145,146,5,.progression 9,3336537202,26914192⟩,
  ⟨146,147,5,.progression 9,3225331507,26010197⟩,
  ⟨147,148,5,.progression 9,3084942113,24921803⟩,
  ⟨148,149,5,.progression 9,2944108935,23892060⟩,
  ⟨149,150,5,.progression 9,4720794970,38532025⟩,
  ⟨150,151,5,.progression 9,5408570556,44562042⟩,
  ⟨151,152,5,.progression 9,4290770054,35809769⟩,
  ⟨152,153,5,.progression 9,4129560767,34880958⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 65230061634 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3157234445,27111222⟩,
  ⟨154,155,5,.progression 9,4524247141,39595443⟩,
  ⟨155,156,5,.progression 9,2907802138,25881865⟩,
  ⟨156,157,5,.progression 9,4842329500,44202697⟩,
  ⟨157,158,5,.progression 9,3323919778,31019695⟩,
  ⟨158,159,5,.progression 9,3842958326,36664581⟩,
  ⟨159,160,5,.progression 9,3674961599,36068473⟩,
  ⟨160,161,5,.progression 9,4107732634,41495450⟩,
  ⟨161,162,5,.progression 9,5059318155,52691978⟩,
  ⟨162,163,4,.progression 9,4301283060,46324284⟩,
  ⟨163,192,4,.progression 9,3097106520,34447851⟩,
  ⟨192,193,4,.progression 9,3946907999,45556679⟩,
  ⟨193,194,4,.progression 9,3785963781,45266150⟩,
  ⟨194,195,4,.progression 9,4112017692,50689045⟩,
  ⟨195,196,4,.progression 9,2608942551,33613039⟩,
  ⟨196,197,4,.progression 9,5817622266,78133022⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 63779109059 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,4,.progression 9,3582298917,50092249⟩,
  ⟨198,199,4,.progression 9,4969219657,72224905⟩,
  ⟨199,200,2,.progression 9,3650427069,55488861⟩,
  ⟨200,201,3,.progression 9,3506628526,55465080⟩,
  ⟨201,202,3,.progression 9,3687360410,61018486⟩,
  ⟨202,256,3,.progression 9,3533869371,61057320⟩,
  ⟨256,257,3,.progression 9,4615307079,83353742⟩,
  ⟨257,258,3,.progression 9,3252987204,61213501⟩,
  ⟨258,260,3,.progression 9,4233104023,83651726⟩,
  ⟨260,261,1,.progression 9,4591346611,95030031⟩,
  ⟨261,262,1,.progression 8,3363661803,72747703⟩,
  ⟨262,264,1,.progression 8,3464997455,78346020⟩,
  ⟨264,265,1,.progression 8,5462656145,128782158⟩,
  ⟨265,266,1,.progression 8,3406421388,84083010⟩,
  ⟨266,267,1,.progression 8,3918283225,101054010⟩,
  ⟨267,269,1,.geometry,3127716064,79004240⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 63588897989 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.geometry,4212686828,101070306⟩,
  ⟨270,271,1,.geometry,4223498980,95494889⟩,
  ⟨271,273,1,.geometry,4064188289,87182526⟩,
  ⟨273,274,1,.geometry,4248177316,85880108⟩,
  ⟨274,275,0,.geometry,3906569063,74639435⟩,
  ⟨275,277,0,.geometry,3908071098,70867160⟩,
  ⟨277,278,0,.geometry,3894279767,66803394⟩,
  ⟨278,279,0,.geometry,3881155874,63084059⟩,
  ⟨279,281,0,.geometry,4281969744,65716467⟩,
  ⟨281,282,0,.geometry,3563848503,51900978⟩,
  ⟨282,283,0,.geometry,4200804265,57806057⟩,
  ⟨283,284,0,.geometry,3907320099,50938225⟩,
  ⟨284,286,0,.geometry,3998219017,49421993⟩,
  ⟨286,287,0,.geometry,4410862408,51424395⟩,
  ⟨287,288,0,.geometry,3783465688,41603662⟩,
  ⟨288,290,0,.geometry,4278735613,44505753⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 65822191959 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3394311199,33383618⟩,
  ⟨291,320,0,.geometry,4547571155,42224027⟩,
  ⟨320,322,0,.geometry,3797962463,33222406⟩,
  ⟨322,323,11,.geometry,3831405331,31769234⟩,
  ⟨323,325,11,.geometry,4542705180,35665388⟩,
  ⟨325,326,11,.geometry,4424428558,32779792⟩,
  ⟨326,327,11,.geometry,4161692711,29198147⟩,
  ⟨327,328,11,.geometry,3915469692,26017095⟩,
  ⟨328,330,11,.geometry,3978720134,25035598⟩,
  ⟨330,331,11,.geometry,4026137023,23938272⟩,
  ⟨331,332,11,.geometry,3928521001,22061780⟩,
  ⟨332,334,11,.geometry,4489086018,23845755⟩,
  ⟨334,335,11,.geometry,4186670110,21016943⟩,
  ⟨335,336,11,.geometry,4081279350,19345125⟩,
  ⟨336,340,11,.geometry,3977640099,17785152⟩,
  ⟨340,341,11,.geometry,4547573932,19207481⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 66267669769 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4373517232,17423732⟩,
  ⟨345,349,11,.geometry,3948655312,14816441⟩,
  ⟨349,352,11,.geometry,4297668207,15215404⟩,
  ⟨352,384,11,.geometry,4379371741,14620989⟩,
  ⟨384,389,11,.geometry,4028695501,12628242⟩,
  ⟨389,394,11,.geometry,4463827394,13201895⟩,
  ⟨394,398,11,.geometry,4554975014,12646031⟩,
  ⟨398,402,11,.geometry,4600584187,12009671⟩,
  ⟨402,407,11,.geometry,4557750385,11169404⟩,
  ⟨407,411,11,.geometry,4253864314,9810435⟩,
  ⟨411,418,11,.geometry,4589855171,9925950⟩,
  ⟨418,452,11,.geometry,4406154866,8954139⟩,
  ⟨452,458,11,.geometry,4919073032,9364346⟩,
  ⟨458,463,10,.geometry,4476893973,8011015⟩,
  ⟨463,470,10,.geometry,4594881534,7760786⟩,
  ⟨470,475,10,.geometry,5189110703,8257766⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 71820694812 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,10,.geometry,4695881356,7043715⟩,
  ⟨482,516,10,.geometry,4804643069,6785581⟩,
  ⟨516,522,10,.geometry,4712738774,6273801⟩,
  ⟨522,528,10,.geometry,4781656104,5995304⟩,
  ⟨528,533,10,.geometry,5297998130,6243686⟩,
  ⟨533,540,10,.geometry,4690271310,5197786⟩,
  ⟨540,544,10,.geometry,3661477616,3843674⟩,
  ⟨544,546,10,.off,1175383941,0⟩,
  ⟨546,581,10,.off,5107821441,0⟩,
  ⟨581,589,10,.off,5156774521,0⟩,
  ⟨589,596,10,.off,5091205100,0⟩,
  ⟨596,604,10,.off,5339040407,0⟩,
  ⟨604,611,10,.off,5310247118,0⟩,
  ⟨611,647,10,.off,5158745942,0⟩,
  ⟨647,654,10,.off,5320002839,0⟩,
  ⟨654,662,10,.off,5305818057,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 75651089272 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,5713852440,0⟩,
  ⟨674,710,10,.off,3325486824,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 75606 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 75606 9039339264 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 157763704963 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86424878357) (y := 71338826606) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 232119156891 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74355451928) (y := 157763704963) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 129009170693 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 65230061634) (y := 63779109059) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 198923212159 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69914041466) (y := 129009170693) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 431042369050 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 232119156891) (y := 198923212159) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 132089861728 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 65822191959) (y := 66267669769) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 195678759717 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 63588897989) (y := 132089861728) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_75606 (atoms : Atoms) : Ideal.Paid params 33664 75606 84690428536 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 75606)
    (x := 75651089272) (y := 9039339264) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_75606 (atoms : Atoms) : Ideal.Paid params 15427 75606 156511123348 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 75606)
    (x := 71820694812) (y := 84690428536) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_75606 atoms)

private theorem M1491_75606 (atoms : Atoms) : Ideal.Paid params 1491 75606 352189883065 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 75606)
    (x := 195678759717) (y := 156511123348) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_75606 atoms)

private theorem M23_75606 (atoms : Atoms) : Ideal.Paid params 23 75606 783232252115 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 75606)
    (x := 431042369050) (y := 352189883065) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_75606 atoms)

private theorem budget : ticks 216597719279 ≤ params.sharpMainLo - ticks 783232252115 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 216597719279 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 783232252115) (amount := 216597719279)
    valid logRange (M23_75606 atoms) budget

end Ideal.G097
