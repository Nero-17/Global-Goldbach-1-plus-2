import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G127 and Blocks.VerifiedGroups.V127. -/
namespace Ideal.G127

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨205138168747677,210266622966368,23,97451⟩
def heads : Array DesignQuote := #[
  ⟨1,4,30159497900859315555,10063325626650890919,6206061553885138648927588⟩,
  ⟨1,5,58429951788816087847,15940202140902395458,5764944433633498892018519⟩,
  ⟨1,6,100121634275098382484,23844270890968744822,5491147600373860422212890⟩,
  ⟨2,5,75204660849987740255,18026823465063603812,5658467887365861709316330⟩,
  ⟨2,6,137045357833068067790,28322913021071085219,5324777996830677324240720⟩,
  ⟨2,7,221020484997917146373,41555790026194697687,5056685264263947989222708⟩,
  ⟨3,7,317634479546874369554,51838122848788669019,5010894011479205212733225⟩,
  ⟨4,7,432802790066398903464,62524353364403296186,5001783295094697566891892⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨3,4,7,.progression 5,22797372256,1046914287⟩,
  ⟨4,5,8,.geometry,0,0⟩,
  ⟨5,6,8,.geometry,0,0⟩,
  ⟨6,7,8,.geometry,0,0⟩,
  ⟨7,8,8,.geometry,0,0⟩,
  ⟨8,9,8,.geometry,0,0⟩,
  ⟨9,10,7,.progression 5,17927093926,672332915⟩,
  ⟨10,11,8,.geometry,0,0⟩,
  ⟨11,12,7,.progression 5,16736646353,593896384⟩,
  ⟨12,13,8,.geometry,0,0⟩,
  ⟨13,14,8,.geometry,0,0⟩,
  ⟨14,15,8,.geometry,0,0⟩,
  ⟨15,16,8,.geometry,0,0⟩,
  ⟨16,17,8,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13959072657,431327166⟩,
  ⟨18,19,8,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 39 23 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 23 39 74164655944 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨19,20,8,.geometry,0,0⟩,
  ⟨20,22,7,.progression 4,12570378789,359160729⟩,
  ⟨22,24,7,.progression 4,11975246568,329596294⟩,
  ⟨24,25,8,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10940273127,281567715⟩,
  ⟨27,28,8,.geometry,0,0⟩,
  ⟨28,29,8,.geometry,0,0⟩,
  ⟨29,31,7,.progression 3,9686442037,227012341⟩,
  ⟨31,32,8,.geometry,0,0⟩,
  ⟨32,33,8,.geometry,0,0⟩,
  ⟨33,35,6,.progression 1,8692009385,187197859⟩,
  ⟨35,66,6,.progression 1,8406534625,176482526⟩,
  ⟨66,67,8,.geometry,0,0⟩,
  ⟨67,70,6,.progression 1,7647241465,149605793⟩,
  ⟨70,72,6,.progression 1,7211965243,135330701⟩,
  ⟨72,75,6,.progression 1,7014617500,129173209⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 75 39 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 39 75 86119835906 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨75,76,8,.geometry,0,0⟩,
  ⟨76,79,6,.progression 0,6479406318,112518628⟩,
  ⟨79,80,6,.progression 0,6167081257,103123072⟩,
  ⟨80,81,8,.geometry,0,0⟩,
  ⟨81,82,6,.progression 0,5748974061,91240364⟩,
  ⟨82,83,8,.geometry,0,0⟩,
  ⟨83,84,6,.progression 0,5274919883,78822765⟩,
  ⟨84,85,6,.progression 0,10036440984,145144892⟩,
  ⟨85,86,6,.progression 11,9481054611,132146529⟩,
  ⟨86,87,6,.progression 11,4531494003,60969483⟩,
  ⟨87,88,8,.geometry,0,0⟩,
  ⟨88,89,8,.geometry,0,0⟩,
  ⟨89,90,6,.progression 11,7945894948,96985497⟩,
  ⟨90,91,6,.progression 11,3742377964,43827952⟩,
  ⟨91,92,6,.progression 11,3688247098,42768260⟩,
  ⟨92,93,6,.progression 11,6842719073,75645416⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 152 75 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 75 152 70921803058 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨93,94,6,.progression 11,3270596562,35195561⟩,
  ⟨94,95,6,.progression 11,3152107005,33221245⟩,
  ⟨95,96,6,.progression 11,6049023042,62362471⟩,
  ⟨96,97,6,.progression 11,5716910903,57302933⟩,
  ⟨97,98,8,.geometry,0,0⟩,
  ⟨98,99,6,.progression 11,10571972923,102431888⟩,
  ⟨99,128,8,.geometry,0,0⟩,
  ⟨128,129,6,.progression 10,2445938702,22751758⟩,
  ⟨129,130,6,.progression 10,6853640152,61148958⟩,
  ⟨130,131,6,.progression 10,6534410685,56732850⟩,
  ⟨131,132,6,.progression 10,2065245031,17431130⟩,
  ⟨132,133,6,.progression 10,3992113852,33137880⟩,
  ⟨133,134,6,.progression 10,5725182134,46561231⟩,
  ⟨134,135,6,.progression 10,3689485980,29578635⟩,
  ⟨135,136,6,.progression 10,1777404648,14045505⟩,
  ⟨136,137,5,.progression 10,6690554904,51854436⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 321 152 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 152 321 69158343004 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨137,138,5,.progression 10,1579184983,12058792⟩,
  ⟨138,139,5,.progression 10,4559493702,34543861⟩,
  ⟨139,140,5,.progression 10,4371076941,32893737⟩,
  ⟨140,141,5,.progression 10,4162485542,31160597⟩,
  ⟨141,142,5,.progression 10,3986387321,29773675⟩,
  ⟨142,143,5,.progression 9,3795733377,27842800⟩,
  ⟨143,144,5,.progression 9,4836150638,34921348⟩,
  ⟨144,145,5,.progression 9,5756072161,40966177⟩,
  ⟨145,146,5,.progression 9,3274609361,23009467⟩,
  ⟨146,147,5,.progression 9,3163205025,22082904⟩,
  ⟨147,148,5,.progression 9,3022555442,20964887⟩,
  ⟨148,149,5,.progression 9,2881447950,19903902⟩,
  ⟨149,150,5,.progression 9,4615980194,31841874⟩,
  ⟨150,151,5,.progression 9,5282245518,36471499⟩,
  ⟨151,152,5,.progression 9,4185012542,29012180⟩,
  ⟨152,153,5,.progression 9,4023422232,28039980⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 689 321 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 321 689 63950550609 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨153,154,5,.progression 9,3071961490,21597164⟩,
  ⟨154,155,5,.progression 9,4395787294,31261607⟩,
  ⟨155,156,5,.progression 9,2821866920,20292333⟩,
  ⟨156,157,5,.progression 9,4691239135,34340734⟩,
  ⟨157,158,5,.progression 9,3215592127,23929158⟩,
  ⟨158,159,5,.progression 9,3712506909,28103704⟩,
  ⟨159,160,5,.progression 9,3543956995,27444486⟩,
  ⟨160,161,5,.progression 9,3954271115,31363084⟩,
  ⟨161,162,5,.progression 9,4861202116,39572419⟩,
  ⟨162,163,5,.progression 9,4129363969,34578971⟩,
  ⟨163,192,5,.progression 9,2974737538,25582990⟩,
  ⟨192,193,5,.progression 9,3793064191,33653775⟩,
  ⟨193,194,5,.progression 9,3640337027,33286314⟩,
  ⟨194,195,5,.progression 9,3955707064,37138317⟩,
  ⟨195,196,5,.progression 9,2511504307,24509809⟩,
  ⟨196,197,5,.progression 9,5604076691,56742789⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1491 689 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 689 1491 61380572542 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨197,198,4,.progression 9,3448241160,36249624⟩,
  ⟨198,199,4,.progression 9,4774831487,52104501⟩,
  ⟨199,200,4,.progression 9,3502208441,39902260⟩,
  ⟨200,201,4,.progression 9,3365608916,39786501⟩,
  ⟨201,202,4,.progression 9,3542481195,43659328⟩,
  ⟨202,256,4,.progression 9,3398251712,43591208⟩,
  ⟨256,257,4,.progression 9,4442672931,59387504⟩,
  ⟨257,258,4,.progression 9,3134345608,43537483⟩,
  ⟨258,260,4,.progression 9,4083598895,59384894⟩,
  ⟨260,261,2,.progression 9,4435678864,67356085⟩,
  ⟨261,262,3,.progression 9,3248006085,51571238⟩,
  ⟨262,264,3,.progression 9,3343044537,55634128⟩,
  ⟨264,265,3,.progression 9,5266077878,91579556⟩,
  ⟨265,266,3,.progression 9,3280765762,59876797⟩,
  ⟨266,267,3,.progression 8,3770241135,71862227⟩,
  ⟨267,269,1,.progression 8,3006519584,59898549⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 3245 1491 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1491 3245 60917956073 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨269,270,1,.progression 8,4042357891,83914326⟩,
  ⟨270,271,1,.progression 8,4044274968,88021279⟩,
  ⟨271,273,1,.progression 8,3884272669,88154298⟩,
  ⟨273,274,1,.geometry,4051060262,87792814⟩,
  ⟨274,275,1,.geometry,3719718438,76301790⟩,
  ⟨275,277,1,.geometry,3725352071,72445499⟩,
  ⟨277,278,1,.geometry,3716820946,68291224⟩,
  ⟨278,279,1,.geometry,3708924124,64489051⟩,
  ⟨279,281,1,.geometry,4097584278,67180085⟩,
  ⟨281,282,1,.geometry,3414818632,53056901⟩,
  ⟨282,283,1,.geometry,4030974178,59093494⟩,
  ⟨283,284,0,.geometry,3750340949,52072703⟩,
  ⟨284,286,0,.geometry,3830445709,50522700⟩,
  ⟨286,287,0,.geometry,4216830131,52569697⟩,
  ⟨287,288,0,.geometry,3609112388,42530239⟩,
  ⟨288,290,0,.geometry,4072785822,45496962⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 7073 3245 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 3245 7073 62967606518 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨290,291,0,.geometry,3223718694,34127119⟩,
  ⟨291,320,0,.geometry,4308801915,43164414⟩,
  ⟨320,322,0,.geometry,3589466194,33962312⟩,
  ⟨322,323,0,.geometry,3621866830,32476775⟩,
  ⟨323,325,0,.geometry,4302628547,36459698⟩,
  ⟨325,326,0,.geometry,4199571282,33509834⟩,
  ⟨326,327,0,.geometry,3958398660,29848418⟩,
  ⟨327,328,0,.geometry,3732170652,26596519⟩,
  ⟨328,330,0,.geometry,3800838233,25593161⟩,
  ⟨330,331,0,.geometry,3855239273,24471392⟩,
  ⟨331,332,11,.geometry,3757740096,22553107⟩,
  ⟨332,334,11,.geometry,4285065055,24376809⟩,
  ⟨334,335,11,.geometry,3987728679,21484994⟩,
  ⟨335,336,11,.geometry,3878514732,19775941⟩,
  ⟨336,340,11,.geometry,3771018620,18181224⟩,
  ⟨340,341,11,.geometry,4301015467,19635224⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 15427 7073 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 7073 15427 63019999870 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨341,345,11,.geometry,4125931624,17811747⟩,
  ⟨345,349,11,.geometry,3715184965,15146389⟩,
  ⟨349,352,11,.geometry,4032808930,15554233⟩,
  ⟨352,384,11,.geometry,4098158941,14946577⟩,
  ⟨384,389,11,.geometry,3758555042,12909449⟩,
  ⟨389,394,11,.geometry,4152568155,13495871⟩,
  ⟨394,398,11,.geometry,4223840175,12927624⟩,
  ⟨398,402,11,.geometry,4252575404,12277088⟩,
  ⟨402,407,11,.geometry,4198957534,11418105⟩,
  ⟨407,411,11,.geometry,3906205795,10028872⟩,
  ⟨411,418,11,.geometry,4199901773,10146952⟩,
  ⟨418,452,11,.geometry,4017845888,9153497⟩,
  ⟨452,458,11,.geometry,4468977774,9572829⟩,
  ⟨458,463,11,.geometry,4066265263,8189362⟩,
  ⟨463,470,11,.geometry,4188290393,7933554⟩,
  ⟨470,475,11,.geometry,4747686579,8441590⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 33664 15427 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 15427 33664 66343707974 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨475,482,11,.geometry,4312759891,7200505⟩,
  ⟨482,516,11,.geometry,4430080197,6936616⟩,
  ⟨516,522,11,.geometry,4362490970,6413436⟩,
  ⟨522,528,11,.geometry,4444296388,6128731⟩,
  ⟨528,533,10,.geometry,4922883755,6382630⟩,
  ⟨533,540,10,.geometry,4344533286,5313445⟩,
  ⟨540,546,10,.geometry,4466753301,5154394⟩,
  ⟨546,581,10,.geometry,4700529305,5112148⟩,
  ⟨581,589,10,.geometry,4729392073,4846071⟩,
  ⟨589,596,10,.geometry,4652822536,4488632⟩,
  ⟨596,604,10,.geometry,4861727085,4414148⟩,
  ⟨604,608,10,.geometry,3303033889,2849698⟩,
  ⟨608,611,10,.off,1513954758,0⟩,
  ⟨611,647,10,.off,4662594525,0⟩,
  ⟨647,654,10,.off,4789919638,0⟩,
  ⟨654,662,10,.off,4758544997,0⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 69975 33664 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 33664 69975 69321557048 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨662,674,10,.off,5103757566,0⟩,
  ⟨674,716,10,.off,4963306777,0⟩,
  ⟨716,728,10,.off,5140282233,0⟩,
  ⟨728,769,10,.off,5104842018,0⟩,
  ⟨769,782,10,.off,5094482693,0⟩,
  ⟨782,795,10,.off,5380195692,0⟩,
  ⟨795,834,10,.off,4212790312,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 97451 69975 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 69975 97451 34999657291 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M39_152 (atoms : Atoms) : Ideal.Paid params 39 152 157041638964 [] :=
  Ideal.Paid.append (o := params) (a := 39) (b := 75) (c := 152)
    (x := 86119835906) (y := 70921803058) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M23_152 (atoms : Atoms) : Ideal.Paid params 23 152 231206294908 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 39) (c := 152)
    (x := 74164655944) (y := 157041638964) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M39_152 atoms)

private theorem M321_1491 (atoms : Atoms) : Ideal.Paid params 321 1491 125331123151 [] :=
  Ideal.Paid.append (o := params) (a := 321) (b := 689) (c := 1491)
    (x := 63950550609) (y := 61380572542) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M152_1491 (atoms : Atoms) : Ideal.Paid params 152 1491 194489466155 [] :=
  Ideal.Paid.append (o := params) (a := 152) (b := 321) (c := 1491)
    (x := 69158343004) (y := 125331123151) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M321_1491 atoms)

private theorem M23_1491 (atoms : Atoms) : Ideal.Paid params 23 1491 425695761063 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 152) (c := 1491)
    (x := 231206294908) (y := 194489466155) (xs := []) (ys := [])
    (by decide) (by decide) (M23_152 atoms) (M152_1491 atoms)

private theorem M3245_15427 (atoms : Atoms) : Ideal.Paid params 3245 15427 125987606388 [] :=
  Ideal.Paid.append (o := params) (a := 3245) (b := 7073) (c := 15427)
    (x := 62967606518) (y := 63019999870) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1491_15427 (atoms : Atoms) : Ideal.Paid params 1491 15427 186905562461 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 3245) (c := 15427)
    (x := 60917956073) (y := 125987606388) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M3245_15427 atoms)

private theorem M33664_97451 (atoms : Atoms) : Ideal.Paid params 33664 97451 104321214339 [] :=
  Ideal.Paid.append (o := params) (a := 33664) (b := 69975) (c := 97451)
    (x := 69321557048) (y := 34999657291) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M15427_97451 (atoms : Atoms) : Ideal.Paid params 15427 97451 170664922313 [] :=
  Ideal.Paid.append (o := params) (a := 15427) (b := 33664) (c := 97451)
    (x := 66343707974) (y := 104321214339) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M33664_97451 atoms)

private theorem M1491_97451 (atoms : Atoms) : Ideal.Paid params 1491 97451 357570484774 [] :=
  Ideal.Paid.append (o := params) (a := 1491) (b := 15427) (c := 97451)
    (x := 186905562461) (y := 170664922313) (xs := []) (ys := [])
    (by decide) (by decide) (M1491_15427 atoms) (M15427_97451 atoms)

private theorem M23_97451 (atoms : Atoms) : Ideal.Paid params 23 97451 783266245837 [] :=
  Ideal.Paid.append (o := params) (a := 23) (b := 1491) (c := 97451)
    (x := 425695761063) (y := 357570484774) (xs := []) (ys := [])
    (by decide) (by decide) (M23_1491 atoms) (M1491_97451 atoms)

private theorem budget : ticks 216614707397 ≤ params.sharpMainLo - ticks 783266245837 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 216614707397 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 783266245837) (amount := 216614707397)
    valid logRange (M23_97451 atoms) budget

end Ideal.G127
