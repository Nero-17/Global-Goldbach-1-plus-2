import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G316 and Blocks.VerifiedGroups.V316. -/
namespace Ideal.G316

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨2499832887014852,2529830881659030,29,271906⟩
def heads : Array DesignQuote := #[
  ⟨1,4,9050944209242744626,3020039742832154108,6501587586032828246648708⟩,
  ⟨1,5,17534983968505836382,4783711246192139118,6039464938986377219313383⟩,
  ⟨2,5,22569126900080537908,5409913712553661886,5927918093147578695473822⟩,
  ⟨2,6,41127692943703044538,8499806736839118771,5578338245920629750226626⟩,
  ⟨2,7,66328858269405356397,12471040099460927716,5297479223362226324130588⟩,
  ⟨2,8,99282458959453172952,17397250238314736715,5089415382666155700929848⟩,
  ⟨3,8,149791715234832749675,22686253069969000242,5021796143461115632568772⟩,
  ⟨4,8,221661323918936322623,29262039517889843230,5005687342333827019987775⟩,
  ⟨5,8,300732787727283655821,35632604741339022998,5000933925607741855619612⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17902121617,648210657⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16711681349,568926459⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,8,.progression 5,13934065640,404405997⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,8,.progression 5,12545310775,333019182⟩,
  ⟨22,24,8,.progression 5,11950142824,304666263⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,8,.progression 5,10915090420,258582948⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86476224131 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 5,9659882932,208277218⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 4,8664387960,171522325⟩,
  ⟨35,66,7,.progression 4,8379128516,161660790⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 4,7620402576,136921575⟩,
  ⟨70,72,7,.progression 3,7185443620,123547778⟩,
  ⟨72,75,7,.progression 3,6988233815,117549797⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 3,6453393054,102065785⟩,
  ⟨79,80,7,.progression 3,6141276449,93615049⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 2,5723437712,82775356⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68013522307 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 2,5249675253,70840643⟩,
  ⟨84,85,7,.progression 2,9986250972,129654962⟩,
  ⟨85,86,7,.progression 1,9431177602,117058873⟩,
  ⟨86,87,7,.progression 1,4506667422,54021997⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,7,.progression 1,7896786337,86002088⟩,
  ⟨90,91,7,.progression 0,3717924811,38783920⟩,
  ⟨91,92,7,.progression 0,3663814400,37769408⟩,
  ⟨92,93,7,.progression 0,6794060324,66063308⟩,
  ⟨93,94,6,.progression 0,3246156050,30512028⟩,
  ⟨94,95,6,.progression 0,3127295772,28616785⟩,
  ⟨95,96,6,.progression 0,5998592241,53313425⟩,
  ⟨96,97,6,.progression 0,5665416351,48446996⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10466147422,84910726⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80595960116 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2418816441,18468445⟩,
  ⟨129,130,6,.progression 12,6770597123,49145166⟩,
  ⟨130,131,6,.progression 12,6450236345,45250503⟩,
  ⟨131,132,6,.progression 12,2036778714,13776938⟩,
  ⟨132,133,6,.progression 12,3934669625,26029566⟩,
  ⟨133,134,6,.progression 12,5638029579,36260909⟩,
  ⟨134,135,6,.progression 12,3630898228,22878641⟩,
  ⟨135,136,6,.progression 12,1747849775,10779661⟩,
  ⟨136,137,6,.progression 12,6573956512,39273552⟩,
  ⟨137,138,6,.progression 12,1550568988,9012650⟩,
  ⟨138,139,6,.progression 12,4474650564,25580999⟩,
  ⟨139,140,6,.progression 12,4287287261,24105397⟩,
  ⟨140,141,6,.progression 11,4079849593,22273998⟩,
  ⟨141,142,6,.progression 11,3904713212,20748894⟩,
  ⟨142,143,6,.progression 11,3715087690,19177783⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 61596752752 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4729818489,23809567⟩,
  ⟨144,145,6,.progression 11,5624671689,27610914⟩,
  ⟨145,146,6,.progression 11,3196691350,15306038⟩,
  ⟨146,147,6,.progression 11,3085850159,14560506⟩,
  ⟨147,148,6,.progression 11,2945901825,13659067⟩,
  ⟨148,149,6,.progression 11,2805484131,12801184⟩,
  ⟨149,150,6,.progression 11,4490267229,20255738⟩,
  ⟨150,151,6,.progression 11,5132596472,22892315⟩,
  ⟨151,152,6,.progression 11,4061297792,17949004⟩,
  ⟨152,153,6,.progression 11,3900428211,17151451⟩,
  ⟨153,154,6,.progression 11,2974204340,13033189⟩,
  ⟨154,155,6,.progression 10,4250045938,18338551⟩,
  ⟨155,156,6,.progression 10,2725150196,11592655⟩,
  ⟨156,157,5,.progression 10,4520867934,18921713⟩,
  ⟨157,158,5,.progression 10,3092470641,12806973⟩,
  ⟨158,159,5,.progression 10,3563191647,14637648⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 61374264556 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3392798490,13837904⟩,
  ⟨160,161,5,.progression 10,3775905251,15334661⟩,
  ⟨161,162,5,.progression 10,4629332775,18769161⟩,
  ⟨162,163,5,.progression 10,3921022164,15914415⟩,
  ⟨163,192,5,.progression 10,2817023639,11471221⟩,
  ⟨192,193,5,.progression 10,3580667591,14672639⟩,
  ⟨193,194,5,.progression 10,3426035134,14154642⟩,
  ⟨194,195,5,.progression 10,3712838231,15473530⟩,
  ⟨195,196,5,.progression 10,2347951989,9934724⟩,
  ⟨196,197,5,.progression 10,5219018065,22454691⟩,
  ⟨197,198,5,.progression 10,3203491796,14037742⟩,
  ⟨198,199,5,.progression 10,4429816424,19791446⟩,
  ⟨199,200,5,.progression 10,3243843441,14848452⟩,
  ⟨200,201,5,.progression 10,3112847984,14568125⟩,
  ⟨201,202,5,.progression 10,3270971133,15719146⟩,
  ⟨202,256,5,.progression 10,3132612468,15462825⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 57462621899 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,5,.progression 10,4088192005,20770657⟩,
  ⟨257,258,5,.progression 10,2879381682,15043551⟩,
  ⟨258,260,5,.progression 10,3743572470,20248103⟩,
  ⟨260,261,5,.progression 10,4060110715,22706952⟩,
  ⟨261,262,5,.progression 10,2974518292,17208590⟩,
  ⟨262,264,5,.progression 10,3064170881,18383386⟩,
  ⟨264,265,5,.progression 10,4830790536,30008119⟩,
  ⟨265,266,5,.progression 10,3012424044,19455689⟩,
  ⟨266,267,4,.progression 10,3458846634,23240130⟩,
  ⟨267,269,4,.progression 10,2755366582,19294254⟩,
  ⟨269,270,4,.progression 10,3704060067,26940664⟩,
  ⟨270,271,4,.progression 10,3705073360,28160784⟩,
  ⟨271,273,4,.progression 10,3557826779,28123818⟩,
  ⟨273,274,4,.progression 10,3709779282,30655588⟩,
  ⟨274,275,4,.progression 10,3405593005,29372838⟩,
  ⟨275,277,4,.progression 10,3409979200,30659729⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 56739958386 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,4,.progression 10,3401313750,31963556⟩,
  ⟨278,279,4,.progression 10,3393218964,33282840⟩,
  ⟨279,281,3,.progression 10,3742143723,38468997⟩,
  ⟨281,282,3,.progression 10,3110348197,33402861⟩,
  ⟨282,283,3,.progression 9,3660696765,41205580⟩,
  ⟨283,284,3,.progression 9,3399842728,39908350⟩,
  ⟨284,286,3,.progression 9,3473621985,42493543⟩,
  ⟨286,287,3,.progression 9,3825458073,48969333⟩,
  ⟨287,288,3,.progression 9,3275415861,43868158⟩,
  ⟨288,290,3,.geometry,3697619313,51258567⟩,
  ⟨290,291,3,.geometry,2927909839,38448878⟩,
  ⟨291,320,2,.geometry,3914260811,48630628⟩,
  ⟨320,322,2,.geometry,3252596360,38263197⟩,
  ⟨322,323,2,.geometry,3273918905,36589533⟩,
  ⟨323,325,2,.geometry,3878903729,41076839⟩,
  ⟨325,326,2,.geometry,3774872415,37753410⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 56647725688 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,2,.geometry,3547913609,33628323⟩,
  ⟨327,328,2,.geometry,3335278023,29964611⟩,
  ⟨328,330,1,.geometry,3384046686,28834188⟩,
  ⟨330,331,1,.geometry,3418087785,27570360⟩,
  ⟨331,332,1,.geometry,3328819079,25409147⟩,
  ⟨332,334,1,.geometry,3796455179,27463793⟩,
  ⟨334,335,1,.geometry,3533504832,24205766⟩,
  ⟨335,336,1,.geometry,3437213632,22280283⟩,
  ⟨336,340,1,.geometry,3342432095,20483613⟩,
  ⟨340,341,1,.geometry,3812738281,22121737⟩,
  ⟨341,345,1,.geometry,3658073034,20067340⟩,
  ⟨345,349,1,.geometry,3294407969,17064450⟩,
  ⟨349,352,1,.geometry,3576594666,17523936⟩,
  ⟨352,384,0,.geometry,3630589448,16839325⟩,
  ⟨384,389,0,.geometry,3318232034,14544223⟩,
  ⟨389,394,0,.geometry,3654046404,15204901⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 56431638752 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3703086808,14564689⟩,
  ⟨398,402,0,.geometry,3714515756,13831768⟩,
  ⟨402,407,0,.geometry,3653394267,12864004⟩,
  ⟨407,411,0,.geometry,3385602306,11298843⟩,
  ⟨411,418,0,.geometry,3624929647,11431870⟩,
  ⟨418,452,0,.geometry,3453410450,10312607⟩,
  ⟨452,458,0,.geometry,3824012764,10785032⟩,
  ⟨458,463,0,.geometry,3463481353,9226370⟩,
  ⟨463,470,0,.geometry,3550783064,8938163⟩,
  ⟨470,475,0,.geometry,4005210914,9510521⟩,
  ⟨475,482,0,.geometry,3620094285,8112273⟩,
  ⟨482,516,0,.geometry,3699204814,7814961⟩,
  ⟨516,522,12,.geometry,3610642092,7225525⟩,
  ⟨522,528,12,.geometry,3641971223,6904761⟩,
  ⟨528,533,12,.geometry,4010126078,7190798⟩,
  ⟨533,540,12,.geometry,3527605150,5986223⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 58644069379 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3614853634,5807023⟩,
  ⟨546,581,12,.geometry,3790855569,5759417⟩,
  ⟨581,589,12,.geometry,3800459885,5459640⟩,
  ⟨589,596,12,.geometry,3724993112,5056932⟩,
  ⟨596,604,12,.geometry,3877261470,4973004⟩,
  ⟨604,611,12,.geometry,3827389506,4641401⟩,
  ⟨611,647,12,.geometry,3688555283,4219958⟩,
  ⟨647,654,12,.geometry,3773394714,4076513⟩,
  ⟨654,662,12,.geometry,3732565509,3807368⟩,
  ⟨662,674,12,.geometry,3985308368,3832730⟩,
  ⟨674,716,12,.geometry,3857658342,3496223⟩,
  ⟨716,728,12,.geometry,3976149979,3394378⟩,
  ⟨728,769,12,.geometry,3929654437,3161019⟩,
  ⟨769,782,12,.geometry,3901927095,2953261⟩,
  ⟨782,795,12,.geometry,4099705425,2919995⟩,
  ⟨795,837,12,.geometry,4004404355,2683673⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 61651379218 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,12,.geometry,4054635834,2554293⟩,
  ⟨852,866,12,.geometry,4097633611,2424294⟩,
  ⟨866,910,12,.geometry,4117967369,2287660⟩,
  ⟨910,924,12,.geometry,4143152415,2160191⟩,
  ⟨924,968,12,.geometry,4322863808,2114770⟩,
  ⟨968,981,12,.geometry,4286295530,1965078⟩,
  ⟨981,990,11,.geometry,2839680722,1236606⟩,
  ⟨990,1024,11,.off,1537727882,0⟩,
  ⟨1024,1037,11,.off,4256453049,0⟩,
  ⟨1037,1051,11,.off,4494574392,0⟩,
  ⟨1051,1097,11,.off,4332835554,0⟩,
  ⟨1097,1155,11,.off,4331777635,0⟩,
  ⟨1155,1182,11,.off,4509953339,0⟩,
  ⟨1182,1238,11,.off,4500571952,0⟩,
  ⟨1238,1291,11,.off,4566517895,0⟩,
  ⟨1291,1345,11,.off,4525090038,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 204675 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 204675 64932473917 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private def rowsL12 : List IndexedBlock := [
  ⟨1345,1372,11,.off,4704761825,0⟩,
  ⟨1372,1377,11,.off,4642938342,0⟩,
  ⟨1377,1410,11,.off,4658454591,0⟩,
  ⟨1410,1415,11,.off,4820805745,0⟩,
  ⟨1415,1420,11,.off,4751021636,0⟩,
  ⟨1420,1423,11,.off,4076061198,0⟩]
private theorem checkedL12 : indexedCheck Publication.point pick params 271906 204675 rowsL12 = true := by decide +kernel
private theorem L12 (atoms : Atoms) : Ideal.Paid params 204675 271906 27654043337 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL12).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 148609482423 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68013522307) (y := 80595960116) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235085706554 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86476224131) (y := 148609482423) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 118836886455 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 61374264556) (y := 57462621899) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 180433639207 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 61596752752) (y := 118836886455) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 415519345761 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235085706554) (y := 180433639207) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 113079364440 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 56647725688) (y := 56431638752) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 169819322826 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 56739958386) (y := 113079364440) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M20670_98458 (atoms : Atoms) : Ideal.Paid params 20670 98458 120295448597 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 98458)
    (x := 58644069379) (y := 61651379218) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (L10 atoms)

private theorem M98458_271906 (atoms : Atoms) : Ideal.Paid params 98458 271906 92586517254 [] :=
  Ideal.Paid.append (o := params) (a := 98458) (b := 204675) (c := 271906)
    (x := 64932473917) (y := 27654043337) (xs := []) (ys := [])
    (by decide) (by decide) (L11 atoms) (L12 atoms)

private theorem M20670_271906 (atoms : Atoms) : Ideal.Paid params 20670 271906 212881965851 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 98458) (c := 271906)
    (x := 120295448597) (y := 92586517254) (xs := []) (ys := [])
    (by decide) (by decide) (M20670_98458 atoms) (M98458_271906 atoms)

private theorem M1996_271906 (atoms : Atoms) : Ideal.Paid params 1996 271906 382701288677 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 271906)
    (x := 169819322826) (y := 212881965851) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_271906 atoms)

private theorem M29_271906 (atoms : Atoms) : Ideal.Paid params 29 271906 798220634438 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 271906)
    (x := 415519345761) (y := 382701288677) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_271906 atoms)

private theorem budget : ticks 201702591106 ≤ params.sharpMainLo - ticks 798220634438 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 201702591106 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 798220634438) (amount := 201702591106)
    valid logRange (M29_271906 atoms) budget

end Ideal.G316
