import OGroup
import OnePlusTwoGRH.Blocks.PublicationBank

/- Adapted from the Change of Basis Project, revision 386c0473,
   Blocks.ReleaseGroups.G248 and Blocks.VerifiedGroups.V248. -/
namespace Ideal.G248

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def params : OrdinaryParams := ⟨1165510467452623,1178331082594601,29,183021⟩
def heads : Array DesignQuote := #[
  ⟨1,4,13255360535858723072,4422929883603338859,6501587718165463103065467⟩,
  ⟨1,5,25680472941814039049,7005874500668280844,6039465061727231657014245⟩,
  ⟨2,5,33053113338929947376,7922964948974484964,5927918213621451652794984⟩,
  ⟨2,6,60232648409680196085,12448196852523373492,5578338359289944675286409⟩,
  ⟨2,7,97140455935148236740,18264175518363984432,5297479331023605736091486⟩,
  ⟨2,8,145401922343876384525,25478743501371220241,5089415486099025825624066⟩,
  ⟨3,8,219374117340440360909,33224631195103612570,5021796245519750906940827⟩,
  ⟨4,8,324629131774388851246,42855048297306420606,5005687444065080972619390⟩,
  ⟨5,8,440431456923243990107,52184913365841559618,5000934027242391483803228⟩]
abbrev Atoms := Ideal.CatalogSound params heads
private abbrev pick := choose params heads

theorem valid : params.Valid := OrdinaryParams.check_sound (by decide +kernel)
theorem logRange : params.hi < 2^200 := by decide

private def rowsL00 : List IndexedBlock := [
  ⟨9,10,8,.progression 5,17921466440,658167983⟩,
  ⟨10,11,9,.geometry,0,0⟩,
  ⟨11,12,8,.progression 5,16731146128,578996260⟩,
  ⟨12,13,9,.geometry,0,0⟩,
  ⟨13,14,9,.geometry,0,0⟩,
  ⟨14,15,9,.geometry,0,0⟩,
  ⟨15,16,9,.geometry,0,0⟩,
  ⟨16,17,9,.geometry,0,0⟩,
  ⟨17,18,7,.progression 5,13952195014,414773213⟩,
  ⟨18,19,9,.geometry,0,0⟩,
  ⟨19,20,9,.geometry,0,0⟩,
  ⟨20,22,7,.progression 5,12562199476,343558839⟩,
  ⟨22,24,7,.progression 5,11966502383,315285512⟩,
  ⟨24,25,9,.geometry,0,0⟩,
  ⟨25,27,7,.progression 4,10930534251,268652769⟩,
  ⟨27,28,9,.geometry,0,0⟩]
private theorem checkedL00 : indexedCheck Publication.point pick params 50 29 rowsL00 = true := by decide +kernel
private theorem L00 (atoms : Atoms) : Ideal.Paid params 29 50 86643478268 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL00).2⟩

private def rowsL01 : List IndexedBlock := [
  ⟨28,29,9,.geometry,0,0⟩,
  ⟨29,31,7,.progression 4,9675473188,216294309⟩,
  ⟨31,32,9,.geometry,0,0⟩,
  ⟨32,33,9,.geometry,0,0⟩,
  ⟨33,35,7,.progression 3,8680132151,179101691⟩,
  ⟨35,66,7,.progression 3,8394921776,168712583⟩,
  ⟨66,67,9,.geometry,0,0⟩,
  ⟨67,70,7,.progression 3,7636329648,142648604⟩,
  ⟨70,72,7,.progression 3,7201452171,128800455⟩,
  ⟨72,75,7,.progression 3,7004282871,122825170⟩,
  ⟨75,76,9,.geometry,0,0⟩,
  ⟨76,79,7,.progression 2,6469554177,106433342⟩,
  ⟨79,80,7,.progression 2,6157507619,97441814⟩,
  ⟨80,81,9,.geometry,0,0⟩,
  ⟨81,82,7,.progression 1,5739769051,85935622⟩,
  ⟨82,83,9,.geometry,0,0⟩]
private theorem checkedL01 : indexedCheck Publication.point pick params 97 50 rowsL01 = true := by decide +kernel
private theorem L01 (atoms : Atoms) : Ideal.Paid params 50 97 68207616242 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL01).2⟩

private def rowsL02 : List IndexedBlock := [
  ⟨83,84,7,.progression 1,5266127807,73802516⟩,
  ⟨84,85,7,.progression 1,10019297424,135382961⟩,
  ⟨85,86,7,.progression 1,9464383425,122830666⟩,
  ⟨86,87,6,.progression 0,4522683077,56909297⟩,
  ⟨87,88,9,.geometry,0,0⟩,
  ⟨88,89,9,.geometry,0,0⟩,
  ⟨89,90,6,.progression 0,7925330297,90050969⟩,
  ⟨90,91,6,.progression 0,3731478891,40579794⟩,
  ⟨91,92,6,.progression 0,3677200494,39569542⟩,
  ⟨92,93,6,.progression 0,6819175195,69706619⟩,
  ⟨93,94,6,.progression 0,3258408966,32346646⟩,
  ⟨94,95,6,.progression 12,3139589351,30378942⟩,
  ⟨95,96,6,.progression 12,6023270542,56421930⟩,
  ⟨96,97,6,.progression 12,5690217506,51037926⟩,
  ⟨97,98,9,.geometry,0,0⟩,
  ⟨98,99,6,.progression 12,10516095879,89087951⟩]
private theorem checkedL02 : indexedCheck Publication.point pick params 200 97 rowsL02 = true := by decide +kernel
private theorem L02 (atoms : Atoms) : Ideal.Paid params 97 200 80941364613 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL02).2⟩

private def rowsL03 : List IndexedBlock := [
  ⟨99,128,9,.geometry,0,0⟩,
  ⟨128,129,6,.progression 12,2431388953,19526006⟩,
  ⟨129,130,6,.progression 12,6808538934,52352898⟩,
  ⟨130,131,6,.progression 12,6488335432,48482745⟩,
  ⟨131,132,6,.progression 12,2049536956,14863486⟩,
  ⟨132,133,6,.progression 12,3960261919,28214439⟩,
  ⟨133,134,6,.progression 12,5676567110,39561456⟩,
  ⟨134,135,6,.progression 12,3656665203,25090713⟩,
  ⟨135,136,6,.progression 12,1760774490,11892115⟩,
  ⟨136,137,6,.progression 11,6625922512,43411795⟩,
  ⟨137,138,6,.progression 11,1563623543,9879245⟩,
  ⟨138,139,6,.progression 11,4513941089,27875714⟩,
  ⟨139,140,6,.progression 11,4326717597,26089899⟩,
  ⟨140,141,6,.progression 11,4119441814,24208009⟩,
  ⟨141,142,6,.progression 11,3944449002,22696357⟩,
  ⟨142,143,6,.progression 11,3754986243,21140516⟩]
private theorem checkedL03 : indexedCheck Publication.point pick params 427 200 rowsL03 = true := by decide +kernel
private theorem L03 (atoms : Atoms) : Ideal.Paid params 200 427 62096436190 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL03).2⟩

private def rowsL04 : List IndexedBlock := [
  ⟨143,144,6,.progression 11,4783218321,26445467⟩,
  ⟨144,145,6,.progression 11,5691693724,30931341⟩,
  ⟨145,146,6,.progression 11,3237082066,17314964⟩,
  ⟨146,147,6,.progression 11,3126357413,16580349⟩,
  ⟨147,148,6,.progression 11,2986561727,15693241⟩,
  ⟨148,149,5,.progression 11,2846045618,14850471⟩,
  ⟨149,150,5,.progression 11,4555423968,23692124⟩,
  ⟨150,151,5,.progression 10,5207416967,26826475⟩,
  ⟨151,152,5,.progression 10,4120808911,20830875⟩,
  ⟨152,153,5,.progression 10,3957825949,19751341⟩,
  ⟨153,154,5,.progression 10,3018204893,14868431⟩,
  ⟨154,155,5,.progression 10,4313278314,21026228⟩,
  ⟨155,156,5,.progression 10,2765888886,13395289⟩,
  ⟨156,157,5,.progression 10,4591038249,22102215⟩,
  ⟨157,158,5,.progression 10,3142774935,15093684⟩,
  ⟨158,159,5,.progression 10,3623762959,17398547⟩]
private theorem checkedL04 : indexedCheck Publication.point pick params 919 427 rowsL04 = true := by decide +kernel
private theorem L04 (atoms : Atoms) : Ideal.Paid params 427 919 62284183942 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL04).2⟩

private def rowsL05 : List IndexedBlock := [
  ⟨159,160,5,.progression 10,3453618679,16619156⟩,
  ⟨160,161,5,.progression 10,3847142340,18602368⟩,
  ⟨161,162,5,.progression 10,4721287003,23000244⟩,
  ⟨162,163,5,.progression 10,4003088396,19702300⟩,
  ⟨163,192,5,.progression 10,2878793659,14330155⟩,
  ⟨192,193,5,.progression 10,3663355141,18511348⟩,
  ⟨193,194,5,.progression 10,3509025972,18018162⟩,
  ⟨194,195,5,.progression 10,3806492454,19843665⟩,
  ⟨195,196,5,.progression 10,2410661597,12870533⟩,
  ⟨196,197,5,.progression 10,5365929005,29353081⟩,
  ⟨197,198,5,.progression 10,3298296102,18502015⟩,
  ⟨198,199,5,.progression 10,4567250516,26280314⟩,
  ⟨199,200,5,.progression 10,3349992782,19875160⟩,
  ⟨200,201,5,.progression 10,3219359739,19624496⟩,
  ⟨201,202,5,.progression 10,3388578075,21317507⟩,
  ⟨202,256,5,.progression 10,3250640724,21095680⟩]
private theorem checkedL05 : indexedCheck Publication.point pick params 1996 919 rowsL05 = true := by decide +kernel
private theorem L05 (atoms : Atoms) : Ideal.Paid params 919 1996 59051058368 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL05).2⟩

private def rowsL06 : List IndexedBlock := [
  ⟨256,257,4,.progression 10,4247802262,28499814⟩,
  ⟨257,258,4,.progression 10,2991587227,20744100⟩,
  ⟨258,260,4,.progression 10,3889116902,28074203⟩,
  ⟨260,261,4,.progression 10,4217608892,31631852⟩,
  ⟨261,262,4,.progression 10,3089642073,24074957⟩,
  ⟨262,264,4,.progression 10,3182472322,25824442⟩,
  ⟨264,265,4,.progression 10,5016852333,42304024⟩,
  ⟨265,266,4,.progression 10,3128135252,27525673⟩,
  ⟨266,267,4,.progression 10,3597839669,32982202⟩,
  ⟨267,269,4,.progression 10,2871627709,27462201⟩,
  ⟨269,270,4,.progression 10,3867375392,38438612⟩,
  ⟨270,271,3,.progression 10,3868083126,40281613⟩,
  ⟨271,273,3,.progression 10,3712961239,40311103⟩,
  ⟨273,274,3,.progression 10,3869841167,44032062⟩,
  ⟨274,275,3,.progression 10,3550976562,42266520⟩,
  ⟨275,277,3,.progression 10,3553988430,44189161⟩]
private theorem checkedL06 : indexedCheck Publication.point pick params 4345 1996 rowsL06 = true := by decide +kernel
private theorem L06 (atoms : Atoms) : Ideal.Paid params 1996 4345 59194553096 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL06).2⟩

private def rowsL07 : List IndexedBlock := [
  ⟨277,278,3,.progression 10,3543245541,46139536⟩,
  ⟨278,279,3,.progression 9,3533099736,47982911⟩,
  ⟨279,281,3,.progression 9,3900142443,55379130⟩,
  ⟨281,282,3,.progression 9,3247758134,48029006⟩,
  ⟨282,283,2,.progression 9,3825495699,59183820⟩,
  ⟨283,284,2,.geometry,3550150457,57403205⟩,
  ⟨284,286,2,.geometry,3624334788,55694532⟩,
  ⟨286,287,2,.geometry,3987858612,57951071⟩,
  ⟨287,288,2,.geometry,3411296646,46883908⟩,
  ⟨288,290,2,.geometry,3847503526,50154322⟩,
  ⟨290,291,1,.geometry,3043329859,37620587⟩,
  ⟨291,320,1,.geometry,4061689532,47582996⟩,
  ⟨320,322,1,.geometry,3378250925,37438907⟩,
  ⟨322,323,1,.geometry,3403490911,35801298⟩,
  ⟨323,325,1,.geometry,4036422869,40191936⟩,
  ⟨325,326,1,.geometry,3932469369,36940103⟩]
private theorem checkedL07 : indexedCheck Publication.point pick params 9475 4345 rowsL07 = true := by decide +kernel
private theorem L07 (atoms : Atoms) : Ideal.Paid params 4345 9475 59086916315 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL07).2⟩

private def rowsL08 : List IndexedBlock := [
  ⟨326,327,1,.geometry,3699982354,32903881⟩,
  ⟨327,328,1,.geometry,3482070877,29319096⟩,
  ⟨328,330,1,.geometry,3539356599,28213025⟩,
  ⟨330,331,1,.geometry,3582652756,26976424⟩,
  ⟨331,332,1,.geometry,3496909712,24861769⟩,
  ⟨332,334,1,.geometry,3997160844,26872152⟩,
  ⟨334,335,0,.geometry,3720086405,23684312⟩,
  ⟨335,336,0,.geometry,3614935045,21800309⟩,
  ⟨336,340,0,.geometry,3511399336,20042345⟩,
  ⟨340,341,0,.geometry,4001055716,21645180⟩,
  ⟨341,345,0,.geometry,3834265310,19635040⟩,
  ⟨345,349,0,.geometry,3448819918,16696840⟩,
  ⟨349,352,0,.geometry,3739612539,17146428⟩,
  ⟨352,384,0,.geometry,3795921336,16476566⟩,
  ⟨384,389,0,.geometry,3477005951,14230906⟩,
  ⟨389,394,0,.geometry,3836937257,14877352⟩]
private theorem checkedL08 : indexedCheck Publication.point pick params 20670 9475 rowsL08 = true := by decide +kernel
private theorem L08 (atoms : Atoms) : Ideal.Paid params 9475 20670 59133553580 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL08).2⟩

private def rowsL09 : List IndexedBlock := [
  ⟨394,398,0,.geometry,3897598795,14250932⟩,
  ⟨398,402,0,.geometry,3918881828,13533800⟩,
  ⟨402,407,0,.geometry,3864033058,12586885⟩,
  ⟨407,411,0,.geometry,3589649271,11055442⟩,
  ⟨411,418,12,.geometry,3851311497,11185604⟩,
  ⟨418,452,12,.geometry,3662899650,10090453⟩,
  ⟨452,458,12,.geometry,4048593199,10552701⟩,
  ⟨458,463,12,.geometry,3660000469,9027616⟩,
  ⟨463,470,12,.geometry,3745044356,8745619⟩,
  ⟨470,475,12,.geometry,4215712511,9305648⟩,
  ⟨475,482,12,.geometry,3802408606,7937521⟩,
  ⟨482,516,12,.geometry,3877019603,7646615⟩,
  ⟨516,522,12,.geometry,3789597931,7069877⟩,
  ⟨522,528,12,.geometry,3831067000,6756023⟩,
  ⟨528,533,12,.geometry,4228436781,7035900⟩,
  ⟨533,540,12,.geometry,3728755665,5857274⟩]
private theorem checkedL09 : indexedCheck Publication.point pick params 45110 20670 rowsL09 = true := by decide +kernel
private theorem L09 (atoms : Atoms) : Ideal.Paid params 20670 45110 61863648130 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL09).2⟩

private def rowsL10 : List IndexedBlock := [
  ⟨540,546,12,.geometry,3830579344,5681935⟩,
  ⟨546,581,12,.geometry,4027671029,5635356⟩,
  ⟨581,589,12,.geometry,4048880021,5342037⟩,
  ⟨589,596,12,.geometry,3979728881,4948005⟩,
  ⟨596,604,12,.geometry,4154534781,4865887⟩,
  ⟨604,611,12,.geometry,4113263719,4541427⟩,
  ⟨611,647,12,.geometry,3976598990,4129063⟩,
  ⟨647,654,12,.geometry,4081047178,3988709⟩,
  ⟨654,662,12,.geometry,4050102433,3725363⟩,
  ⟨662,674,12,.geometry,4339191633,3750181⟩,
  ⟨674,716,12,.geometry,4215056281,3420923⟩,
  ⟨716,728,12,.geometry,4360329691,3321273⟩,
  ⟨728,769,12,.geometry,4325226613,3092941⟩,
  ⟨769,782,12,.geometry,4311218369,2889660⟩,
  ⟨782,795,12,.geometry,4547414035,2857113⟩,
  ⟨795,837,11,.geometry,4428885556,2625882⟩]
private theorem checkedL10 : indexedCheck Publication.point pick params 98458 45110 rowsL10 = true := by decide +kernel
private theorem L10 (atoms : Atoms) : Ideal.Paid params 45110 98458 66854544309 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL10).2⟩

private def rowsL11 : List IndexedBlock := [
  ⟨837,852,11,.geometry,4469386983,2499290⟩,
  ⟨852,858,11,.geometry,2023648162,1083108⟩,
  ⟨858,866,11,.off,2476376634,0⟩,
  ⟨866,910,11,.off,4507363314,0⟩,
  ⟨910,924,11,.off,4518420080,0⟩,
  ⟨924,968,11,.off,4696884176,0⟩,
  ⟨968,981,11,.off,4639240127,0⟩,
  ⟨981,1024,11,.off,4741461074,0⟩,
  ⟨1024,1037,11,.off,4624756862,0⟩,
  ⟨1037,1051,11,.off,4900532891,0⟩,
  ⟨1051,1097,11,.off,4740960073,0⟩,
  ⟨1097,1155,11,.off,4757073620,0⟩,
  ⟨1155,1182,11,.off,4971548444,0⟩,
  ⟨1182,1229,11,.off,3516263911,0⟩]
private theorem checkedL11 : indexedCheck Publication.point pick params 183021 98458 rowsL11 = true := by decide +kernel
private theorem L11 (atoms : Atoms) : Ideal.Paid params 98458 183021 59587498749 [] :=
  ⟨(Ideal.indexed_sound Publication.point_known (Ideal.choose_sound atoms valid logRange) valid logRange checkedL11).2⟩

private theorem M50_200 (atoms : Atoms) : Ideal.Paid params 50 200 149148980855 [] :=
  Ideal.Paid.append (o := params) (a := 50) (b := 97) (c := 200)
    (x := 68207616242) (y := 80941364613) (xs := []) (ys := [])
    (by decide) (by decide) (L01 atoms) (L02 atoms)

private theorem M29_200 (atoms : Atoms) : Ideal.Paid params 29 200 235792459123 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 50) (c := 200)
    (x := 86643478268) (y := 149148980855) (xs := []) (ys := [])
    (by decide) (by decide) (L00 atoms) (M50_200 atoms)

private theorem M427_1996 (atoms : Atoms) : Ideal.Paid params 427 1996 121335242310 [] :=
  Ideal.Paid.append (o := params) (a := 427) (b := 919) (c := 1996)
    (x := 62284183942) (y := 59051058368) (xs := []) (ys := [])
    (by decide) (by decide) (L04 atoms) (L05 atoms)

private theorem M200_1996 (atoms : Atoms) : Ideal.Paid params 200 1996 183431678500 [] :=
  Ideal.Paid.append (o := params) (a := 200) (b := 427) (c := 1996)
    (x := 62096436190) (y := 121335242310) (xs := []) (ys := [])
    (by decide) (by decide) (L03 atoms) (M427_1996 atoms)

private theorem M29_1996 (atoms : Atoms) : Ideal.Paid params 29 1996 419224137623 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 200) (c := 1996)
    (x := 235792459123) (y := 183431678500) (xs := []) (ys := [])
    (by decide) (by decide) (M29_200 atoms) (M200_1996 atoms)

private theorem M4345_20670 (atoms : Atoms) : Ideal.Paid params 4345 20670 118220469895 [] :=
  Ideal.Paid.append (o := params) (a := 4345) (b := 9475) (c := 20670)
    (x := 59086916315) (y := 59133553580) (xs := []) (ys := [])
    (by decide) (by decide) (L07 atoms) (L08 atoms)

private theorem M1996_20670 (atoms : Atoms) : Ideal.Paid params 1996 20670 177415022991 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 4345) (c := 20670)
    (x := 59194553096) (y := 118220469895) (xs := []) (ys := [])
    (by decide) (by decide) (L06 atoms) (M4345_20670 atoms)

private theorem M45110_183021 (atoms : Atoms) : Ideal.Paid params 45110 183021 126442043058 [] :=
  Ideal.Paid.append (o := params) (a := 45110) (b := 98458) (c := 183021)
    (x := 66854544309) (y := 59587498749) (xs := []) (ys := [])
    (by decide) (by decide) (L10 atoms) (L11 atoms)

private theorem M20670_183021 (atoms : Atoms) : Ideal.Paid params 20670 183021 188305691188 [] :=
  Ideal.Paid.append (o := params) (a := 20670) (b := 45110) (c := 183021)
    (x := 61863648130) (y := 126442043058) (xs := []) (ys := [])
    (by decide) (by decide) (L09 atoms) (M45110_183021 atoms)

private theorem M1996_183021 (atoms : Atoms) : Ideal.Paid params 1996 183021 365720714179 [] :=
  Ideal.Paid.append (o := params) (a := 1996) (b := 20670) (c := 183021)
    (x := 177415022991) (y := 188305691188) (xs := []) (ys := [])
    (by decide) (by decide) (M1996_20670 atoms) (M20670_183021 atoms)

private theorem M29_183021 (atoms : Atoms) : Ideal.Paid params 29 183021 784944851802 [] :=
  Ideal.Paid.append (o := params) (a := 29) (b := 1996) (c := 183021)
    (x := 419224137623) (y := 365720714179) (xs := []) (ys := [])
    (by decide) (by decide) (M29_1996 atoms) (M1996_183021 atoms)

private theorem budget : ticks 214942868364 ≤ params.sharpMainLo - ticks 784944851802 := by decide +kernel

set_option maxRecDepth 65536

theorem atoms : Atoms :=
  Ideal.catalog_atoms (o := params) (entries := heads) valid logRange (by decide +kernel)

theorem available : Ideal.OrdinaryRay params 214942868364 :=
  Ideal.groupBudget_of_paid (o := params) (cash := 784944851802) (amount := 214942868364)
    valid logRange (M29_183021 atoms) budget

end Ideal.G248
